import Connes.Prism.Shift
import Connes.Pack.Perfect
import Deprecated.Connes.Phase3Wing.HarpTable

/-! The paired layout uses a single key on both activation signs.
At gates 18 and 52 use the adjusted middle comparison. -/
namespace MIPStar.Connes.Phase3Wing.Iris

open Square Prism

def rows : List (Clip.Request 60) :=
  [⟨(0,0),[(1,0),(2,0)]⟩, ⟨(0,1),[(1,0),(2,1)]⟩, ⟨(0,0),[(3,0),(6,0),(52,0)]⟩,
   ⟨(0,1),[(3,0),(6,1),(39,0)]⟩, ⟨(0,0),[(25,0),(27,0)]⟩, ⟨(0,1),[(12,0),(47,0),(52,0)]⟩,
   ⟨(0,0),[(19,0),(21,0)]⟩, ⟨(0,1),[(10,0),(45,0)]⟩, ⟨(0,0),[(33,0),(45,0),(47,0)]⟩,
   ⟨(0,1),[(33,0),(34,0)]⟩, ⟨(1,0),[(4,0),(7,0)]⟩, ⟨(1,1),[(4,0),(7,1),(57,0)]⟩,
   ⟨(1,0),[(9,0),(11,0),(43,0),(48,0)]⟩, ⟨(1,1),[(31,0),(43,0),(58,0)]⟩,
   ⟨(1,0),[(14,0),(41,0)]⟩, ⟨(1,1),[(28,0),(29,0)]⟩, ⟨(1,0),[(44,0),(57,0),(58,0)]⟩,
   ⟨(1,1),[(40,0),(44,0)]⟩, ⟨(1,0),[(17,0),(51,0)]⟩, ⟨(1,1),[(51,0),(53,0),(55,0)]⟩,
   ⟨(1,0),[(36,0),(46,0)]⟩, ⟨(1,1),[(9,0),(41,0),(46,0)]⟩, ⟨(1,0),[(38,0),(53,0)]⟩,
   ⟨(1,1),[(48,0),(49,0)]⟩, ⟨(2,0),[(5,0),(8,1)]⟩, ⟨(2,1),[(5,0),(8,0)]⟩,
   ⟨(2,0),[(32,0),(59,0)]⟩, ⟨(2,1),[(24,0),(59,0)]⟩, ⟨(2,0),[(30,0),(50,0)]⟩,
   ⟨(2,1),[(50,0),(56,0)]⟩, ⟨(2,0),[(16,0),(42,0)]⟩, ⟨(2,1),[(15,0),(42,0)]⟩,
   ⟨(2,0),[(13,0),(54,0)]⟩, ⟨(2,1),[(18,0),(54,0)]⟩, ⟨(3,0),[(4,0),(5,0)]⟩,
   ⟨(3,1),[(4,0),(5,1)]⟩, ⟨(3,0),[(14,0),(15,0)]⟩, ⟨(3,1),[(9,0)]⟩, ⟨(3,0),[(17,0),(18,0)]⟩,
   ⟨(3,1),[(17,0),(18,1)]⟩, ⟨(4,0),[(25,0),(26,0)]⟩, ⟨(4,1),[(25,0),(26,1)]⟩,
   ⟨(4,0),[(33,0)]⟩, ⟨(4,1),[(13,1)]⟩, ⟨(5,0),[(31,0)]⟩, ⟨(5,1),[(28,0)]⟩,
   ⟨(5,0),[(10,0),(11,0)]⟩, ⟨(5,1),[(27,1)]⟩, ⟨(6,0),[(7,0),(8,0)]⟩, ⟨(6,1),[(7,0),(8,1)]⟩,
   ⟨(10,0),[(18,0)]⟩, ⟨(10,1),[(46,0)]⟩, ⟨(12,0),[(44,0)]⟩, ⟨(12,1),[(4,0)]⟩,
   ⟨(13,0),[(58,0)]⟩, ⟨(13,1),[(53,0)]⟩, ⟨(16,0),[(48,0)]⟩, ⟨(16,1),[(4,0)]⟩,
   ⟨(19,0),[(4,0),(20,0)]⟩, ⟨(19,1),[(51,0)]⟩, ⟨(20,0),[(2,0)]⟩, ⟨(20,1),[(12,1)]⟩,
   ⟨(21,0),[(54,0)]⟩, ⟨(21,1),[(22,0),(5,1)]⟩, ⟨(22,0),[(1,0)]⟩, ⟨(22,1),[(52,0)]⟩,
   ⟨(23,0),[(4,0),(24,0)]⟩, ⟨(23,1),[(4,0),(24,1)]⟩, ⟨(23,0),[(0,0)]⟩,
   ⟨(23,1),[(14,0)]⟩, ⟨(24,0),[(40,0)]⟩, ⟨(24,1),[(35,0)]⟩, ⟨(26,0),[(2,0)]⟩,
   ⟨(26,1),[(43,0)]⟩, ⟨(27,0),[(50,0)]⟩, ⟨(27,1),[(42,1)]⟩, ⟨(30,0),[(10,0),(49,0)]⟩,
   ⟨(30,1),[(3,1),(29,0)]⟩, ⟨(31,0),[(59,0)]⟩, ⟨(31,1),[(16,1)]⟩, ⟨(32,0),[(23,0)]⟩,
   ⟨(32,1),[(7,0)]⟩, ⟨(35,0),[(34,0),(5,0)]⟩, ⟨(35,1),[(34,0),(5,1)]⟩, ⟨(35,0),[(1,0)]⟩,
   ⟨(35,1),[(45,0)]⟩, ⟨(36,0),[(47,0)]⟩, ⟨(36,1),[(5,1)]⟩, ⟨(37,0),[(0,0)]⟩,
   ⟨(37,1),[(55,0),(18,1)]⟩, ⟨(38,0),[(37,0),(5,0)]⟩, ⟨(38,1),[(16,1)]⟩, ⟨(40,0),[(13,0)]⟩,
   ⟨(40,1),[(39,0),(16,1)]⟩, ⟨(41,0),[(19,0)]⟩, ⟨(41,1),[(26,1)]⟩, ⟨(56,0),[(57,0)]⟩,
   ⟨(56,1),[(28,0)]⟩]

def scheme : Pack.Layout 49 60 := fun i => rows.get ⟨i.val,i.isLt⟩

def lenses : List (Lens 98) :=
  [.key 9 1, .key 23 1, .key 33 1, .key 39 1, .key 43 1, .key 47 1, .key 49 1,
   .pair 10 11 0 1 0, .pair 24 25 1 0 0, .pair 12 21 0 0 0, .key 51 1, .pair 12 46 0 0 1,
   .key 53 1, .key 55 1, .pair 14 36 0 0 1, .pair 31 36 0 0 1, .key 57 1, .pair 38 39 0 0 0,
   .pair 38 39 0 1 0, .key 59 1, .key 61 1, .key 63 1, .key 65 1, .key 69 1, .key 71 1,
   .pair 40 41 0 0 0, .key 73 1, .key 75 1, .pair 15 45 0 0 1, .pair 77 15 0 0 1, .key 77 1,
   .key 79 1, .key 81 1, .pair 8 9 0 0 0, .pair 82 83 0 0 0, .key 85 1, .key 87 1, .key 89 1,
   .key 91 1, .pair 3 93 0 0 2, .key 93 1, .key 95 1, .pair 30 31 0 0 0, .pair 12 13 0 0 0,
   .pair 16 17 0 0 0, .pair 7 8 0 0 0, .pair 20 21 0 0 0, .pair 5 8 0 0 0, .pair 12 23 0 0 0,
   .pair 76 23 0 0 1, .pair 28 29 0 0 0, .pair 18 19 0 0 0, .pair 2 5 0 0 0,
   .pair 19 22 0 0 0, .pair 32 33 0 0 0, .pair 19 89 0 0 1, .key 97 1, .pair 11 16 0 0 0,
   .pair 13 16 0 0 0, .pair 26 27 0 0 0]

def find : Plan 98 60 := fun y => lenses.get ⟨y.val,y.isLt⟩

def smaller : CGame := Pack.rect scheme

def rest : List (Clip.Request 60) :=
  [⟨(10,0),[(5,0),(11,0)]⟩, ⟨(10,1),[(5,1),(11,0)]⟩, ⟨(3,1),[(14,0),(15,1)]⟩,
   ⟨(19,1),[(4,0),(20,1)]⟩, ⟨(21,0),[(5,0),(22,0)]⟩, ⟨(3,0),[(30,0),(29,0)]⟩,
   ⟨(3,1),[(30,1),(29,0)]⟩, ⟨(37,0),[(38,0),(5,0)]⟩, ⟨(37,1),[(38,0),(5,1)]⟩,
   ⟨(40,0),[(16,0),(39,0)]⟩, ⟨(10,0),[(30,0),(49,0)]⟩, ⟨(10,1),[(30,1),(49,0)]⟩,
   ⟨(37,0),[(18,0),(55,0)]⟩]

def extra : Clip.Scheme 13 60 := fun i => rest.get ⟨i.val,i.isLt⟩

def codes : List (Clip.Recipe 111 60) :=
  [.use 0, .use 1, .use 34, .use 35, .use 48, .use 49, .both (3,0) (9,0) 37, .use 37, .use 98,
   .use 99, .both (12,0) (4,0) 53, .use 53, .both (4,0) (13,0) 43, .use 43, .use 36, .use 100,
   .both (4,0) (16,0) 57, .both (4,1) (16,1) 57, .use 38, .use 39, .use 58, .use 101,
   .use 102, .use 63, .use 66, .use 67, .use 40, .use 41, .both (27,0) (5,0) 47,
   .both (27,1) (5,1) 47, .both (28,0) (5,0) 45, .both (28,1) (5,1) 45, .use 103, .use 104,
   .both (31,0) (5,0) 44, .both (31,1) (5,1) 44, .both (7,0) (32,0) 81, .both (7,1) (32,1) 81,
   .both (33,0) (4,0) 42, .both (33,1) (4,0) 42, .use 82, .use 83, .both (36,0) (5,0) 87,
   .use 87, .use 105, .use 106, .use 107, .use 93, .both (41,0) (26,0) 95, .use 95,
   .both (27,0) (42,0) 75, .use 75, .both (43,0) (26,0) 73, .both (43,1) (26,1) 73,
   .both (35,0) (24,0) 71, .both (35,1) (24,1) 71, .use 52, .both (12,1) (44,0) 52,
   .both (19,0) (41,0) 94, .both (19,1) (41,0) 94, .both (31,0) (16,0) 79, .use 79,
   .both (45,0) (35,0) 85, .both (45,1) (35,0) 85, .both (10,0) (46,0) 51, .use 51,
   .both (47,0) (36,0) 86, .both (47,1) (36,0) 86, .both (12,0) (20,0) 61,
   .both (12,1) (20,1) 61, .both (48,0) (16,0) 56, .both (48,1) (16,1) 56, .use 108, .use 109,
   .both (23,0) (14,0) 69, .use 69, .both (40,0) (24,0) 70, .both (40,1) (24,1) 70, .use 74,
   .both (27,1) (50,1) 74, .both (19,0) (51,0) 59, .use 59, .use 50, .both (10,1) (18,1) 50,
   .both (52,0) (22,0) 65, .both (52,1) (22,0) 65, .both (53,0) (13,0) 55,
   .both (53,1) (13,1) 55, .use 62, .both (21,1) (54,1) 62, .use 110, .use 89, .use 92,
   .both (40,1) (13,1) 92, .both (38,0) (16,0) 91, .use 91, .both (28,0) (56,0) 97,
   .both (28,1) (56,1) 97, .both (57,0) (56,0) 96, .both (57,1) (56,1) 96,
   .both (58,0) (13,0) 54, .both (58,1) (13,1) 54, .use 78, .both (31,1) (59,1) 78,
   .both (23,0) (32,0) 80, .both (23,1) (32,1) 80, .use 2, .use 3, .use 11, .use 10, .use 24,
   .use 25, .both (0,0) (37,0) 88, .both (0,1) (37,0) 88, .use 4, .both (0,1) (27,0) 4,
   .both (0,0) (23,0) 68, .both (0,1) (23,0) 68, .use 6, .both (0,1) (19,0) 6, .both (0,0) (10,0) 7, .use 7,
   .both (0,0) (12,0) 5, .use 5, .use 8, .use 9, .solo (0,0), .both (0,1) (21,0) 6, .use 23,
   .use 12, .use 13, .both (1,0) (31,0) 13, .use 15, .both (1,0) (28,0) 15,
   .both (1,1) (14,0) 14, .use 14, .use 21, .use 16, .use 17, .both (1,0) (40,0) 17, .use 19,
   .use 18, .both (1,1) (22,0) 64, .both (1,0) (22,0) 64, .both (1,1) (35,0) 84,
   .both (1,0) (35,0) 84, .both (1,1) (36,0) 20, .use 20, .both (1,1) (38,0) 22, .use 22,
   .use 26, .both (2,1) (32,1) 26, .use 28, .both (2,1) (30,0) 28, .both (2,0) (26,0) 72,
   .both (2,1) (26,0) 72, .both (2,0) (24,0) 27, .use 27, .both (2,0) (20,0) 60,
   .both (2,1) (20,0) 60, .both (2,0) (18,0) 33, .use 33, .use 30, .both (2,1) (16,0) 30,
   .use 32, .both (2,1) (13,0) 32, .both (2,0) (56,0) 29, .use 29, .solo (2,0), .use 31]

def guide : Clip.Guide 111 60 53 32 := fun u =>
  codes.get ⟨(Trit.idxA u).val,(Trit.idxA u).isLt⟩

def sources : List (Clip.Origin 53 32 60) :=
  [⟨.inl 0,![0, 1, 2, 2],fun y =>
       if y = 0 then (0,0) else
       if y = 1 then (0,1) else
       (0,2)⟩,
   ⟨.inl 0,![2, 2, 0, 1],fun y =>
       if y = 0 then (0,0) else
       if y = 1 then (0,1) else
       (0,2)⟩,
   ⟨.inr 0,![0, 1, 2, 2],fun y =>
       if y = 0 then (0,0) else
       if y = 3 then (16,0) else
       if y = 6 then (2,0) else
       (42,0)⟩,
   ⟨.inr 0,![2, 2, 0, 1],fun y =>
       if y = 0 then (0,0) else
       if y = 3 then (16,0) else
       if y = 6 then (2,0) else
       (23,0)⟩,
   ⟨.inr 4,![0, 1, 2, 2],fun y =>
       if y = 0 then (0,0) else
       if y = 25 then (13,0) else
       (39,0)⟩,
   ⟨.inr 8,![2, 2, 0, 1],fun y =>
       if y = 0 then (0,0) else
       if y = 12 then (34,0) else
       if y = 47 then (33,0) else
       (42,0)⟩,
   ⟨.inr 6,![0, 1, 2, 2],fun y =>
       if y = 0 then (0,0) else
       if y = 19 then (40,0) else
       (44,0)⟩,
   ⟨.inr 7,![2, 2, 0, 1],fun y =>
       if y = 0 then (0,0) else
       if y = 10 then (41,0) else
       (31,0)⟩,
   ⟨.inr 9,![0, 1, 2, 2],fun y =>
       if y = 0 then (0,0) else
       if y = 33 then (19,0) else
       if y = 45 then (31,0) else
       (33,0)⟩,
   ⟨.inr 9,![2, 2, 0, 1],fun y =>
       if y = 0 then (0,0) else
       if y = 33 then (19,0) else
       (20,0)⟩,
   ⟨.inr 1,![0, 1, 2, 2],fun y =>
       if y = 1 then (0,1) else
       if y = 4 then (19,1) else
       (2,1)⟩,
   ⟨.inr 1,![2, 2, 0, 1],fun y =>
       if y = 1 then (0,1) else
       if y = 4 then (19,1) else
       if y = 7 then (2,1) else
       (49,1)⟩,
   ⟨.inr 11,![2, 2, 0, 1],fun y =>
       if y = 1 then (0,1) else
       if y = 9 then (3,1) else
       if y = 11 then (4,1) else
       if y = 43 then (26,1) else
       (35,1)⟩,
   ⟨.inr 12,![0, 1, 2, 2],fun y =>
       if y = 1 then (0,1) else
       if y = 31 then (51,1) else
       if y = 43 then (26,1) else
       (50,1)⟩,
   ⟨.inr 14,![2, 2, 0, 1],fun y =>
       if y = 1 then (0,1) else
       if y = 14 then (37,1) else
       (29,1)⟩,
   ⟨.inr 13,![0, 1, 2, 2],fun y =>
       if y = 1 then (0,1) else
       if y = 28 then (48,1) else
       (16,1)⟩,
   ⟨.inr 15,![2, 2, 0, 1],fun y =>
       if y = 1 then (0,1) else
       if y = 44 then (28,1) else
       if y = 57 then (49,1) else
       (50,1)⟩,
   ⟨.inr 16,![0, 1, 2, 2],fun y =>
       if y = 1 then (0,1) else
       if y = 40 then (46,1) else
       (28,1)⟩,
   ⟨.inr 17,![2, 2, 0, 1],fun y =>
       if y = 1 then (0,1) else
       if y = 17 then (9,1) else
       (40,1)⟩,
   ⟨.inr 17,![0, 1, 2, 2],fun y =>
       if y = 1 then (0,1) else
       if y = 51 then (40,1) else
       if y = 53 then (43,1) else
       (45,1)⟩,
   ⟨.inr 20,![2, 2, 0, 1],fun y =>
       if y = 1 then (0,1) else
       if y = 36 then (33,1) else
       (32,1)⟩,
   ⟨.inr 15,![0, 1, 2, 2],fun y =>
       if y = 1 then (0,1) else
       if y = 9 then (3,1) else
       if y = 41 then (29,1) else
       (32,1)⟩,
   ⟨.inr 21,![2, 2, 0, 1],fun y =>
       if y = 1 then (0,1) else
       if y = 38 then (47,1) else
       (43,1)⟩,
   ⟨.inr 11,![0, 1, 2, 2],fun y =>
       if y = 1 then (0,1) else
       if y = 48 then (35,1) else
       (36,1)⟩,
   ⟨.inr 2,![0, 1, 2, 2],fun y =>
       if y = 2 then (0,2) else
       if y = 5 then (22,2) else
       (2,2)⟩,
   ⟨.inr 2,![2, 2, 0, 1],fun y =>
       if y = 2 then (0,2) else
       if y = 5 then (22,2) else
       (2,2)⟩,
   ⟨.inr 22,![0, 1, 2, 2],fun y =>
       if y = 2 then (0,2) else
       if y = 32 then (52,2) else
       (51,2)⟩,
   ⟨.inr 25,![2, 2, 0, 1],fun y =>
       if y = 2 then (0,2) else
       if y = 24 then (38,2) else
       (51,2)⟩,
   ⟨.inr 23,![0, 1, 2, 2],fun y =>
       if y = 2 then (0,2) else
       if y = 30 then (36,2) else
       (39,2)⟩,
   ⟨.inr 30,![2, 2, 0, 1],fun y =>
       if y = 2 then (0,2) else
       if y = 50 then (39,2) else
       (49,2)⟩,
   ⟨.inr 28,![0, 1, 2, 2],fun y =>
       if y = 2 then (0,2) else
       if y = 16 then (47,2) else
       (25,2)⟩,
   ⟨.inr 31,![2, 2, 0, 1],fun y =>
       if y = 2 then (0,2) else
       if y = 15 then (7,2) else
       (25,2)⟩,
   ⟨.inr 29,![0, 1, 2, 2],fun y =>
       if y = 2 then (0,2) else
       if y = 13 then (50,2) else
       (44,2)⟩,
   ⟨.inr 27,![2, 2, 0, 1],fun y =>
       if y = 2 then (0,2) else
       if y = 18 then (45,2) else
       (44,2)⟩,
   ⟨.inl 1,![0, 1, 2, 2],fun y =>
       if y = 3 then (1,0) else
       if y = 4 then (1,1) else
       (1,2)⟩,
   ⟨.inl 1,![2, 2, 0, 1],fun y =>
       if y = 3 then (1,0) else
       if y = 4 then (1,1) else
       (1,2)⟩,
   ⟨.inl 7,![0, 1, 2, 2],fun y =>
       if y = 3 then (7,0) else
       if y = 14 then (7,1) else
       (7,2)⟩,
   ⟨.inl 3,![2, 2, 0, 1],fun y =>
       if y = 3 then (3,0) else
       (3,1)⟩,
   ⟨.inl 9,![0, 1, 2, 2],fun y =>
       if y = 3 then (9,0) else
       if y = 17 then (9,1) else
       (9,2)⟩,
   ⟨.inl 9,![2, 2, 0, 1],fun y =>
       if y = 3 then (9,0) else
       if y = 17 then (9,1) else
       (9,2)⟩,
   ⟨.inl 13,![0, 2, 1, 2],fun y =>
       if y = 25 then (13,0) else
       if y = 4 then (13,1) else
       (13,2)⟩,
   ⟨.inl 13,![2, 0, 2, 1],fun y =>
       if y = 25 then (13,0) else
       if y = 4 then (13,1) else
       (13,2)⟩,
   ⟨.inl 19,![0, 2, 1, 2],fun y =>
       if y = 33 then (19,0) else
       (19,1)⟩,
   ⟨.inl 6,![2, 0, 2, 1],fun y =>
       if y = 4 then (6,1) else
       (6,2)⟩,
   ⟨.inl 17,![0, 2, 2, 1],fun y =>
       if y = 31 then (17,1) else
       (17,2)⟩,
   ⟨.inl 15,![2, 1, 0, 2],fun y =>
       if y = 28 then (15,1) else
       (15,2)⟩,
   ⟨.inl 4,![0, 2, 2, 1],fun y =>
       if y = 10 then (4,0) else
       if y = 11 then (4,1) else
       (4,2)⟩,
   ⟨.inl 14,![2, 1, 0, 2],fun y =>
       if y = 27 then (14,0) else
       (14,2)⟩,
   ⟨.inl 2,![0, 1, 2, 2],fun y =>
       if y = 6 then (2,0) else
       if y = 7 then (2,1) else
       (2,2)⟩,
   ⟨.inl 2,![2, 2, 0, 1],fun y =>
       if y = 6 then (2,0) else
       if y = 7 then (2,1) else
       (2,2)⟩,
   ⟨.inl 41,![0, 1, 2, 2],fun y =>
       if y = 10 then (41,0) else
       (41,2)⟩,
   ⟨.inl 32,![2, 2, 0, 1],fun y =>
       if y = 10 then (32,0) else
       (32,1)⟩,
   ⟨.inl 28,![0, 1, 2, 2],fun y =>
       if y = 12 then (28,0) else
       (28,1)⟩,
   ⟨.inl 5,![2, 2, 0, 1],fun y =>
       if y = 12 then (5,0) else
       (5,1)⟩,
   ⟨.inl 50,![0, 2, 2, 1],fun y =>
       if y = 58 then (50,1) else
       (50,2)⟩,
   ⟨.inl 43,![2, 1, 0, 2],fun y =>
       if y = 53 then (43,1) else
       (43,2)⟩,
   ⟨.inl 35,![0, 2, 2, 1],fun y =>
       if y = 48 then (35,1) else
       (35,2)⟩,
   ⟨.inl 8,![2, 1, 0, 2],fun y =>
       if y = 4 then (8,1) else
       (8,2)⟩,
   ⟨.inl 10,![0, 1, 2, 2],fun y =>
       if y = 19 then (10,0) else
       if y = 4 then (10,1) else
       (10,2)⟩,
   ⟨.inl 40,![2, 2, 0, 1],fun y =>
       if y = 19 then (40,0) else
       (40,1)⟩,
   ⟨.inr 26,![0, 2, 1, 2],fun y =>
       if y = 20 then (34,2) else
       (0,2)⟩,
   ⟨.inl 34,![2, 1, 0, 2],fun y =>
       if y = 12 then (34,0) else
       (34,2)⟩,
   ⟨.inl 44,![0, 1, 2, 2],fun y =>
       if y = 21 then (44,0) else
       (44,2)⟩,
   ⟨.inl 11,![2, 2, 0, 1],fun y =>
       if y = 21 then (11,0) else
       if y = 22 then (11,1) else
       (11,2)⟩,
   ⟨.inr 18,![1, 2, 0, 2],fun y =>
       if y = 22 then (42,1) else
       (0,1)⟩,
   ⟨.inl 42,![2, 0, 2, 1],fun y =>
       if y = 52 then (42,0) else
       (42,1)⟩,
   ⟨.inl 12,![0, 1, 2, 2],fun y =>
       if y = 23 then (12,0) else
       if y = 4 then (12,1) else
       (12,2)⟩,
   ⟨.inl 12,![2, 2, 0, 1],fun y =>
       if y = 23 then (12,0) else
       if y = 4 then (12,1) else
       (12,2)⟩,
   ⟨.inr 5,![0, 2, 1, 2],fun y =>
       if y = 0 then (0,0) else
       (37,0)⟩,
   ⟨.inl 37,![2, 2, 0, 1],fun y =>
       if y = 23 then (37,0) else
       (37,1)⟩,
   ⟨.inl 38,![0, 2, 2, 1],fun y =>
       if y = 40 then (38,1) else
       (38,2)⟩,
   ⟨.inl 27,![2, 1, 0, 2],fun y =>
       if y = 35 then (27,1) else
       (27,2)⟩,
   ⟨.inr 24,![0, 2, 1, 2],fun y =>
       if y = 26 then (26,2) else
       (0,2)⟩,
   ⟨.inl 26,![2, 1, 0, 2],fun y =>
       if y = 43 then (26,1) else
       (26,2)⟩,
   ⟨.inl 39,![0, 1, 2, 2],fun y =>
       if y = 27 then (39,0) else
       (39,2)⟩,
   ⟨.inl 25,![2, 2, 0, 1],fun y =>
       if y = 27 then (25,0) else
       (25,2)⟩,
   ⟨.inl 36,![0, 2, 2, 1],fun y =>
       if y = 10 then (36,0) else
       if y = 49 then (36,1) else
       (36,2)⟩,
   ⟨.inl 16,![2, 1, 0, 2],fun y =>
       if y = 3 then (16,0) else
       if y = 29 then (16,1) else
       (16,2)⟩,
   ⟨.inl 51,![0, 2, 1, 2],fun y =>
       if y = 31 then (51,1) else
       (51,2)⟩,
   ⟨.inl 30,![2, 0, 2, 1],fun y =>
       if y = 31 then (30,1) else
       (30,2)⟩,
   ⟨.inl 52,![0, 2, 2, 1],fun y =>
       if y = 23 then (52,0) else
       (52,2)⟩,
   ⟨.inl 18,![2, 1, 0, 2],fun y =>
       if y = 7 then (18,1) else
       (18,2)⟩,
   ⟨.inl 20,![0, 2, 1, 2],fun y =>
       if y = 34 then (20,0) else
       if y = 35 then (20,1) else
       (20,2)⟩,
   ⟨.inl 20,![2, 0, 2, 1],fun y =>
       if y = 34 then (20,0) else
       if y = 35 then (20,1) else
       (20,2)⟩,
   ⟨.inr 19,![1, 2, 0, 2],fun y =>
       if y = 35 then (31,1) else
       (0,1)⟩,
   ⟨.inl 31,![2, 0, 2, 1],fun y =>
       if y = 45 then (31,0) else
       (31,1)⟩,
   ⟨.inl 33,![0, 2, 1, 2],fun y =>
       if y = 47 then (33,0) else
       (33,1)⟩,
   ⟨.inl 21,![2, 0, 2, 1],fun y =>
       if y = 36 then (21,1) else
       (21,2)⟩,
   ⟨.inr 3,![0, 2, 1, 2],fun y =>
       if y = 37 then (45,0) else
       (0,0)⟩,
   ⟨.inl 45,![2, 2, 0, 1],fun y =>
       if y = 37 then (45,0) else
       if y = 55 then (45,1) else
       (45,2)⟩,
   ⟨.inl 22,![0, 2, 1, 2],fun y =>
       if y = 37 then (22,0) else
       if y = 38 then (22,1) else
       (22,2)⟩,
   ⟨.inl 47,![2, 0, 2, 1],fun y =>
       if y = 38 then (47,1) else
       (47,2)⟩,
   ⟨.inl 46,![0, 2, 1, 2],fun y =>
       if y = 40 then (46,1) else
       (46,2)⟩,
   ⟨.inl 23,![2, 0, 2, 1],fun y =>
       if y = 39 then (23,0) else
       if y = 40 then (23,1) else
       (23,2)⟩,
   ⟨.inl 29,![0, 2, 1, 2],fun y =>
       if y = 19 then (29,0) else
       (29,1)⟩,
   ⟨.inl 24,![2, 0, 2, 1],fun y =>
       if y = 41 then (24,1) else
       (24,2)⟩,
   ⟨.inl 49,![0, 2, 2, 1],fun y =>
       if y = 57 then (49,1) else
       (49,2)⟩,
   ⟨.inl 48,![2, 1, 0, 2],fun y =>
       if y = 28 then (48,1) else
       (48,2)⟩]

def witness : Fin 98 → Clip.Origin 53 32 60 := fun i =>
  sources.get ⟨i.val,i.isLt⟩

end MIPStar.Connes.Phase3Wing.Iris
