#!/usr/bin/env bash
# Replay the same trusted exports on Linux arm64 in a disposable local container.
# The Docker image must already be present. Nothing is pulled or uploaded.
# This local check uses no bubblewrap and does not certify registry acceptance.
set -euo pipefail
if [[ $# != 4 || $1 != --trusted-local-exports ]]; then
  echo "Usage: $0 --trusted-local-exports EXPORT_DIRECTORY LEAN_PREFIX CON_RON" >&2
  exit 2
fi
image=buildpack-deps@sha256:d9fa089b548818a571c07903daffdda163d38b0c835915967a381285b9a993cb
host=${DOCKER_HOST:-$(docker context inspect --format '{{.Endpoints.docker.Host}}')}
case $host in
  unix://*) ;;
  *) echo "This local check requires a Unix socket." >&2; exit 2 ;;
esac
exports=$(cd "$2" && pwd -P)
toolchain=$(cd "$3" && pwd -P)
checker=$(cd "$(dirname "$4")" && pwd -P)/$(basename "$4")
config=$(pwd -P)/comparator.json
for path in "$exports/challenge.export" "$exports/solution.export" "$config" \
    "$toolchain/bin/lean" "$toolchain/bin/lake" "$toolchain/bin/leanchecker" "$checker"; do
  test -f "$path"
done

# Give the checker only the pinned tools, text exports and comparator configuration.
# A private tmpfs holds scratch files, including an empty temporary project.
echo "$image"
docker --host "$host" run --rm --pull=never --platform linux/arm64 \
  --network none --cap-drop ALL --security-opt no-new-privileges \
  --read-only --user 65534:65534 --cpus 3 --memory 6g --memory-swap 6g \
  --pids-limit 128 --tmpfs /tmp:rw,noexec,nosuid,nodev,size=512m,mode=1777 \
  --mount "type=bind,src=$exports/challenge.export,dst=/challenge.export,readonly" \
  --mount "type=bind,src=$exports/solution.export,dst=/solution.export,readonly" \
  --mount "type=bind,src=$config,dst=/comparator.json,readonly" \
  --mount "type=bind,src=$toolchain,dst=/opt/lean,readonly" \
  --mount "type=bind,src=$checker,dst=/con-ron,readonly" \
  --env HOME=/tmp/home --env TMPDIR=/tmp --env LEAN_NUM_THREADS=3 \
  --env LEAN_ABORT_ON_PANIC=1 "$image" bash -euo pipefail -c '
    export PATH=/opt/lean/bin:/usr/bin:/bin
    mkdir /tmp/home /tmp/work
    cd /tmp/work
    uname -sm
    test "$(id -u)" = 65534
    lean --version
    sha256sum /challenge.export /solution.export /comparator.json /con-ron
    time lake comparator --config /comparator.json \
      --challenge-from-export /challenge.export --solution-from-export /solution.export \
      --inadvisably-no-sandbox
    time /con-ron --jobs=2 --verified /solution.export 2>&1 | tee verdict.log
    grep -Eq "^con-ron: accepted [1-9][0-9]* declarations \\(--verified\\)( t=[0-9.]+s)?$" verdict.log
    if [[ -r /sys/fs/cgroup/memory.peak ]]; then
      echo "Peak cgroup memory in bytes"
      cat /sys/fs/cgroup/memory.peak
    fi
  '
