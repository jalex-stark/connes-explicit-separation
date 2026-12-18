module

public import Connes.ClipChunks
public import Connes.Wire57
public import Connes.SixBalanced

@[expose] public section
/-! CLIP §5. The ternary scheme on Cove57 and its two certificates. -/
namespace MIPStar.Connes.Clip57

open Square Cove57

def rows : List (Clip.Request 86) :=
  [⟨(0,0),[(1,0),(2,0)]⟩, ⟨(0,1),[(1,0),(2,1)]⟩, ⟨(3,0),[(4,0),(5,0)]⟩, ⟨(3,1),[(4,0),(5,1)]⟩,
   ⟨(6,0),[(7,0),(8,0)]⟩, ⟨(6,1),[(7,0),(8,1)]⟩, ⟨(10,0),[(9,0),(5,0)]⟩,
   ⟨(10,1),[(9,0),(5,1)]⟩, ⟨(3,0),[(11,0),(12,0)]⟩, ⟨(3,1),[(11,0),(12,1)]⟩,
   ⟨(3,0),[(13,0),(14,0)]⟩, ⟨(3,1),[(13,0),(14,1)]⟩, ⟨(4,0),[(15,0),(16,0)]⟩,
   ⟨(4,1),[(15,0),(16,1)]⟩, ⟨(17,0),[(4,0),(18,0)]⟩, ⟨(17,1),[(4,0),(18,1)]⟩,
   ⟨(19,0),[(4,0),(20,0)]⟩, ⟨(19,1),[(4,0),(20,1)]⟩, ⟨(3,0),[(21,0),(22,0)]⟩,
   ⟨(3,1),[(21,0),(22,1)]⟩, ⟨(3,0),[(23,0),(24,0)]⟩, ⟨(3,1),[(23,0),(24,1)]⟩,
   ⟨(3,0),[(25,0),(26,0)]⟩, ⟨(3,1),[(25,0),(26,1)]⟩, ⟨(27,0),[(28,0),(5,0)]⟩,
   ⟨(27,1),[(28,0),(5,1)]⟩, ⟨(3,0),[(29,0),(30,0)]⟩, ⟨(3,1),[(29,0),(30,1)]⟩,
   ⟨(31,0),[(4,0),(32,0)]⟩, ⟨(31,1),[(4,0),(32,1)]⟩, ⟨(3,0),[(33,0),(34,0)]⟩,
   ⟨(3,1),[(33,0),(34,1)]⟩, ⟨(35,0),[(4,0),(36,0)]⟩, ⟨(35,1),[(4,0),(36,1)]⟩,
   ⟨(38,0),[(37,0),(5,0)]⟩, ⟨(38,1),[(37,0),(5,1)]⟩, ⟨(3,0),[(39,0),(40,0)]⟩,
   ⟨(3,1),[(39,0),(40,1)]⟩, ⟨(41,0),[(4,0),(42,0)]⟩, ⟨(41,1),[(4,0),(42,1)]⟩,
   ⟨(43,0),[(44,0),(5,0)]⟩, ⟨(43,1),[(44,0),(5,1)]⟩, ⟨(4,0),[(45,0),(46,0)]⟩,
   ⟨(4,1),[(45,0),(46,1)]⟩, ⟨(47,0),[(48,0),(49,0)]⟩, ⟨(47,1),[(48,0),(49,1)]⟩,
   ⟨(4,0),[(50,0),(51,0)]⟩, ⟨(4,1),[(50,0),(51,1)]⟩, ⟨(13,0),[(61,0),(62,0)]⟩,
   ⟨(13,1),[(61,0),(62,1)]⟩, ⟨(10,0),[(66,0),(36,0)]⟩, ⟨(10,1),[(66,0),(36,1)]⟩,
   ⟨(17,0),[(29,0),(68,0)]⟩, ⟨(17,1),[(29,0),(68,1)]⟩, ⟨(27,0),[(71,0),(30,0)]⟩,
   ⟨(27,1),[(71,0),(30,1)]⟩, ⟨(75,0),[(74,0),(76,0)]⟩, ⟨(75,1),[(74,0),(76,1)]⟩,
   ⟨(79,0),[(80,0),(81,0)]⟩, ⟨(79,1),[(80,0),(81,1)]⟩, ⟨(52,0),[(19,0)]⟩, ⟨(53,0),[(19,0)]⟩,
   ⟨(54,0),[(19,0)]⟩, ⟨(43,0),[(34,0)]⟩, ⟨(55,0),[(16,0)]⟩, ⟨(56,0),[(13,0)]⟩,
   ⟨(57,0),[(46,0)]⟩, ⟨(58,0),[(12,0)]⟩, ⟨(59,0),[(60,0)]⟩, ⟨(59,1),[(60,1)]⟩,
   ⟨(63,0),[(24,0)]⟩, ⟨(64,0),[(26,0)]⟩, ⟨(65,0),[(24,0)]⟩, ⟨(35,0),[(23,0)]⟩,
   ⟨(67,0),[(28,0)]⟩, ⟨(69,0),[(63,0)]⟩, ⟨(70,0),[(31,0)]⟩, ⟨(10,0),[(18,0)]⟩,
   ⟨(17,0),[(23,0)]⟩, ⟨(17,0),[(25,0)]⟩, ⟨(27,0),[(26,0)]⟩, ⟨(72,0),[(18,0)]⟩,
   ⟨(73,0),[(21,0)]⟩, ⟨(77,0),[(78,0)]⟩, ⟨(77,1),[(78,0)]⟩, ⟨(82,0),[(79,0)]⟩,
   ⟨(83,0),[(18,0)]⟩, ⟨(84,0),[(64,0)]⟩, ⟨(85,0),[(41,0)]⟩, ⟨(0,0),[(3,0),(6,0)]⟩,
   ⟨(0,1),[(3,0),(6,1)]⟩, ⟨(1,1),[(4,0),(7,1)]⟩, ⟨(1,0),[(4,0),(7,0),(80,0)]⟩,
   ⟨(2,0),[(5,0),(8,1),(49,0),(62,0)]⟩, ⟨(2,1),[(5,0),(8,0),(76,0)]⟩, ⟨(0,0),[(73,0),(79,0)]⟩,
   ⟨(0,1),[(35,0),(73,0)]⟩, ⟨(0,0),[(27,0),(56,0)]⟩, ⟨(0,0),[(64,0),(74,0)]⟩,
   ⟨(0,1),[(47,0),(64,0),(77,0)]⟩, ⟨(0,1),[(17,0),(56,0)]⟩, ⟨(0,0),[(61,0),(63,0)]⟩,
   ⟨(0,1),[(15,0),(63,0)]⟩, ⟨(0,0),[(43,0),(57,0)]⟩, ⟨(0,1),[(43,0),(45,0)]⟩,
   ⟨(0,0),[(65,0),(66,0)]⟩, ⟨(0,1),[(9,0),(57,0),(65,0)]⟩, ⟨(0,0),[(37,0),(77,0)]⟩,
   ⟨(0,0),[(47,0),(50,0)]⟩, ⟨(1,1),[(48,0),(58,0),(59,0)]⟩,
   ⟨(1,0),[(48,0),(55,0),(72,0),(75,0)]⟩, ⟨(1,1),[(38,0),(80,0)]⟩, ⟨(1,0),[(38,0),(82,0)]⟩,
   ⟨(1,1),[(29,0),(70,0)]⟩, ⟨(1,1),[(10,0),(11,0)]⟩, ⟨(1,0),[(10,0),(52,0),(58,0)]⟩,
   ⟨(1,0),[(13,0),(59,0)]⟩, ⟨(1,1),[(23,0),(52,0)]⟩, ⟨(1,0),[(23,0),(53,0),(78,0)]⟩,
   ⟨(1,1),[(25,0),(53,0),(55,0)]⟩, ⟨(1,1),[(39,0),(83,0),(85,1)]⟩, ⟨(1,0),[(39,0),(85,0)]⟩,
   ⟨(1,1),[(72,0),(82,0)]⟩, ⟨(1,0),[(33,0),(83,0)]⟩, ⟨(1,1),[(75,0),(78,0)]⟩,
   ⟨(1,0),[(70,0),(71,0)]⟩, ⟨(2,1),[(32,0),(69,0)]⟩, ⟨(2,1),[(46,0),(60,0)]⟩,
   ⟨(2,0),[(34,0),(54,0)]⟩, ⟨(2,0),[(30,0),(69,0)]⟩, ⟨(2,0),[(20,0),(22,0)]⟩,
   ⟨(2,1),[(22,0),(54,0)]⟩, ⟨(2,0),[(18,0),(67,0)]⟩, ⟨(2,0),[(14,0),(16,0)]⟩,
   ⟨(2,1),[(16,0),(62,0)]⟩, ⟨(2,0),[(24,0),(76,0)]⟩, ⟨(2,0),[(40,0),(84,0)]⟩,
   ⟨(2,1),[(42,0),(84,0)]⟩, ⟨(2,0),[(51,0),(60,0)]⟩, ⟨(2,1),[(67,0),(68,0)]⟩,
   ⟨(0,0),[(41,0)]⟩, ⟨(0,0),[(19,0)]⟩, ⟨(0,0),[(31,0)]⟩, ⟨(1,1),[(21,0)]⟩, ⟨(1,1),[(28,0)]⟩,
   ⟨(1,0),[(44,0)]⟩, ⟨(2,0),[(81,0)]⟩, ⟨(2,0),[(36,0)]⟩, ⟨(2,0),[(12,0)]⟩, ⟨(2,0),[(26,0)]⟩]

def scheme : Clip.Scheme 150 86 := fun i => rows.get ⟨i.val,i.isLt⟩

def game : CGame := Clip.game scheme

def probes : List (Clip.Probe 150) :=
  [.key 0, .key 91, .key 93, .key 2, .key 12, .pair 2 3, .key 4, .pair 4 5, .pair 4 5,
   .pair 6 7, .key 6, .pair 8 9, .pair 8 9, .key 48, .pair 10 11, .pair 12 13, .pair 12 13,
   .key 14, .pair 14 15, .key 16, .pair 16 17, .pair 18 19, .pair 18 19, .pair 20 21,
   .pair 20 21, .pair 22 23, .pair 22 23, .key 24, .pair 24 25, .pair 26 27, .pair 26 27,
   .key 28, .pair 28 29, .pair 30 31, .pair 30 31, .key 32, .pair 32 33, .pair 34 35, .key 34,
   .pair 36 37, .pair 36 37, .key 38, .pair 38 39, .key 40, .pair 40 41, .pair 42 43,
   .pair 42 43, .key 44, .pair 44 45, .pair 44 45, .pair 46 47, .pair 46 47, .key 60, .key 61,
   .key 62, .key 64, .key 65, .key 66, .key 67, .key 68, .pair 68 69, .pair 48 49,
   .pair 48 49, .key 70, .key 71, .key 72, .pair 50 51, .key 74, .pair 52 53, .key 75,
   .key 76, .pair 54 55, .key 81, .key 82, .pair 56 57, .key 56, .pair 56 57, .key 83,
   .pair 83 84, .key 58, .pair 58 59, .pair 58 59, .key 85, .key 86, .key 87, .key 88]

def find : Fin 86 → Clip.Probe 150 := fun y => probes.get ⟨y.val,y.isLt⟩

def codes : List (Clip.Recipe 150 86) :=
  [.use 0, .use 1, .use 2, .use 3, .use 4, .use 5, .use 6, .use 7, .use 8, .use 9, .use 10,
   .use 11, .use 12, .use 13, .use 14, .use 15, .use 16, .use 17, .use 18, .use 19, .use 20,
   .use 21, .use 22, .use 23, .use 24, .use 25, .use 26, .use 27, .use 28, .use 29, .use 30,
   .use 31, .use 32, .use 33, .use 34, .use 35, .use 36, .use 37, .use 38, .use 39, .use 40,
   .use 41, .use 42, .use 43, .use 44, .use 45, .use 46, .use 47, .both (19,0) (52,0) 60,
   .both (19,1) (52,0) 60, .both (19,0) (53,0) 61, .both (19,1) (53,0) 61,
   .both (19,0) (54,0) 62, .both (19,1) (54,1) 62, .use 63, .both (43,1) (34,1) 63, .use 64,
   .both (55,1) (16,1) 64, .use 65, .both (56,1) (13,0) 65, .use 66, .both (57,1) (46,1) 66,
   .use 67, .both (58,1) (12,1) 67, .use 68, .use 69, .use 48, .use 49, .use 70,
   .both (63,1) (24,1) 70, .use 71, .both (64,1) (26,1) 71, .use 72, .both (65,1) (24,1) 72,
   .use 50, .use 51, .use 73, .both (35,1) (23,0) 73, .both (28,0) (67,0) 74,
   .both (28,1) (67,1) 74, .use 52, .use 53, .both (63,0) (69,0) 75, .both (63,1) (69,1) 75,
   .both (31,0) (70,0) 76, .both (31,1) (70,0) 76, .use 54, .use 55, .use 77,
   .both (10,1) (18,1) 77, .use 78, .both (17,1) (23,0) 78, .use 79, .both (17,1) (25,0) 79,
   .use 80, .both (27,1) (26,1) 80, .use 81, .both (72,1) (18,1) 81, .use 82,
   .both (73,1) (21,0) 82, .use 56, .use 57, .use 83, .use 84, .use 58, .use 59,
   .both (79,0) (82,0) 85, .both (79,1) (82,0) 85, .use 86, .both (83,1) (18,1) 86,
   .both (64,0) (84,0) 87, .both (64,1) (84,1) 87, .both (41,0) (85,0) 88,
   .both (41,1) (85,0) 88, .use 89, .use 90, .use 91, .use 92, .use 93, .use 94, .use 140,
   .both (0,1) (41,0) 140, .use 95, .both (0,1) (79,0) 95, .both (0,0) (35,0) 96, .use 96,
   .use 97, .both (0,1) (27,0) 97, .use 98, .use 99, .use 141, .both (0,1) (19,0) 141,
   .both (0,0) (17,0) 100, .use 100, .use 101, .use 102, .use 142, .both (0,1) (31,0) 142,
   .use 103, .use 104, .use 105, .use 106, .use 107, .solo (0,1), .use 108, .solo (0,1),
   .use 109, .use 110, .use 111, .use 112, .use 113, .both (1,0) (29,0) 113, .use 143,
   .both (1,0) (21,0) 143, .use 114, .use 115, .both (1,1) (13,0) 116, .use 116, .use 117,
   .use 118, .use 119, .both (1,0) (25,0) 119, .use 144, .both (1,0) (28,0) 144, .use 120,
   .use 121, .use 122, .use 123, .use 124, .use 125, .solo (1,1), .use 145, .use 146,
   .use 126, .both (2,0) (46,0) 127, .use 127, .use 147, .both (2,1) (36,0) 147, .use 128,
   .both (2,1) (34,0) 128, .use 129, .both (2,1) (30,0) 129, .use 130, .use 131, .use 132,
   .both (2,1) (18,0) 132, .use 148, .both (2,1) (12,0) 148, .use 133, .use 134, .use 135,
   .both (2,1) (24,0) 135, .use 149, .both (2,1) (26,0) 149, .use 136, .use 137, .use 138,
   .use 139]

def guide : Clip.Guide 150 86 57 42 := fun u =>
  codes.get ⟨(Trit.idxA u).val,(Trit.idxA u).isLt⟩

def sources : List (Clip.Origin 57 42 86) :=
  [⟨.inl 0,![0, 1, 2, 2],fun y =>
       if y = 0 then (0,0) else
       if y = 1 then (0,1) else
       (0,2)⟩,
   ⟨.inl 0,![2, 2, 0, 1],fun y =>
       if y = 0 then (0,0) else
       if y = 1 then (0,1) else
       (0,2)⟩,
   ⟨.inl 1,![0, 1, 2, 2],fun y =>
       if y = 3 then (1,0) else
       if y = 4 then (1,1) else
       (1,2)⟩,
   ⟨.inl 1,![2, 2, 0, 1],fun y =>
       if y = 3 then (1,0) else
       if y = 4 then (1,1) else
       (1,2)⟩,
   ⟨.inl 2,![0, 1, 2, 2],fun y =>
       if y = 6 then (2,0) else
       if y = 7 then (2,1) else
       (2,2)⟩,
   ⟨.inl 2,![2, 2, 0, 1],fun y =>
       if y = 6 then (2,0) else
       if y = 7 then (2,1) else
       (2,2)⟩,
   ⟨.inl 3,![0, 2, 1, 2],fun y =>
       if y = 9 then (3,0) else
       if y = 10 then (3,1) else
       (3,2)⟩,
   ⟨.inl 3,![2, 0, 2, 1],fun y =>
       if y = 9 then (3,0) else
       if y = 10 then (3,1) else
       (3,2)⟩,
   ⟨.inl 4,![0, 1, 2, 2],fun y =>
       if y = 3 then (4,0) else
       if y = 11 then (4,1) else
       (4,2)⟩,
   ⟨.inl 4,![2, 2, 0, 1],fun y =>
       if y = 3 then (4,0) else
       if y = 11 then (4,1) else
       (4,2)⟩,
   ⟨.inl 5,![0, 1, 2, 2],fun y =>
       if y = 3 then (5,0) else
       if y = 13 then (5,1) else
       (5,2)⟩,
   ⟨.inl 5,![2, 2, 0, 1],fun y =>
       if y = 3 then (5,0) else
       if y = 13 then (5,1) else
       (5,2)⟩,
   ⟨.inl 6,![0, 2, 1, 2],fun y =>
       if y = 15 then (6,0) else
       if y = 4 then (6,1) else
       (6,2)⟩,
   ⟨.inl 6,![2, 0, 2, 1],fun y =>
       if y = 15 then (6,0) else
       if y = 4 then (6,1) else
       (6,2)⟩,
   ⟨.inl 7,![0, 1, 2, 2],fun y =>
       if y = 17 then (7,0) else
       if y = 4 then (7,1) else
       (7,2)⟩,
   ⟨.inl 7,![2, 2, 0, 1],fun y =>
       if y = 17 then (7,0) else
       if y = 4 then (7,1) else
       (7,2)⟩,
   ⟨.inl 8,![0, 1, 2, 2],fun y =>
       if y = 19 then (8,0) else
       if y = 4 then (8,1) else
       (8,2)⟩,
   ⟨.inl 8,![2, 2, 0, 1],fun y =>
       if y = 19 then (8,0) else
       if y = 4 then (8,1) else
       (8,2)⟩,
   ⟨.inl 9,![0, 1, 2, 2],fun y =>
       if y = 3 then (9,0) else
       if y = 21 then (9,1) else
       (9,2)⟩,
   ⟨.inl 9,![2, 2, 0, 1],fun y =>
       if y = 3 then (9,0) else
       if y = 21 then (9,1) else
       (9,2)⟩,
   ⟨.inl 10,![0, 1, 2, 2],fun y =>
       if y = 3 then (10,0) else
       if y = 23 then (10,1) else
       (10,2)⟩,
   ⟨.inl 10,![2, 2, 0, 1],fun y =>
       if y = 3 then (10,0) else
       if y = 23 then (10,1) else
       (10,2)⟩,
   ⟨.inl 11,![0, 1, 2, 2],fun y =>
       if y = 3 then (11,0) else
       if y = 25 then (11,1) else
       (11,2)⟩,
   ⟨.inl 11,![2, 2, 0, 1],fun y =>
       if y = 3 then (11,0) else
       if y = 25 then (11,1) else
       (11,2)⟩,
   ⟨.inl 12,![0, 1, 2, 2],fun y =>
       if y = 27 then (12,0) else
       if y = 28 then (12,1) else
       (12,2)⟩,
   ⟨.inl 12,![2, 2, 0, 1],fun y =>
       if y = 27 then (12,0) else
       if y = 28 then (12,1) else
       (12,2)⟩,
   ⟨.inl 13,![0, 1, 2, 2],fun y =>
       if y = 3 then (13,0) else
       if y = 29 then (13,1) else
       (13,2)⟩,
   ⟨.inl 13,![2, 2, 0, 1],fun y =>
       if y = 3 then (13,0) else
       if y = 29 then (13,1) else
       (13,2)⟩,
   ⟨.inl 14,![0, 1, 2, 2],fun y =>
       if y = 31 then (14,0) else
       if y = 4 then (14,1) else
       (14,2)⟩,
   ⟨.inl 14,![2, 2, 0, 1],fun y =>
       if y = 31 then (14,0) else
       if y = 4 then (14,1) else
       (14,2)⟩,
   ⟨.inl 15,![0, 1, 2, 2],fun y =>
       if y = 3 then (15,0) else
       if y = 33 then (15,1) else
       (15,2)⟩,
   ⟨.inl 15,![2, 2, 0, 1],fun y =>
       if y = 3 then (15,0) else
       if y = 33 then (15,1) else
       (15,2)⟩,
   ⟨.inl 16,![0, 1, 2, 2],fun y =>
       if y = 35 then (16,0) else
       if y = 4 then (16,1) else
       (16,2)⟩,
   ⟨.inl 16,![2, 2, 0, 1],fun y =>
       if y = 35 then (16,0) else
       if y = 4 then (16,1) else
       (16,2)⟩,
   ⟨.inl 17,![0, 2, 1, 2],fun y =>
       if y = 37 then (17,0) else
       if y = 38 then (17,1) else
       (17,2)⟩,
   ⟨.inl 17,![2, 0, 2, 1],fun y =>
       if y = 37 then (17,0) else
       if y = 38 then (17,1) else
       (17,2)⟩,
   ⟨.inl 18,![0, 1, 2, 2],fun y =>
       if y = 3 then (18,0) else
       if y = 39 then (18,1) else
       (18,2)⟩,
   ⟨.inl 18,![2, 2, 0, 1],fun y =>
       if y = 3 then (18,0) else
       if y = 39 then (18,1) else
       (18,2)⟩,
   ⟨.inl 19,![0, 1, 2, 2],fun y =>
       if y = 41 then (19,0) else
       if y = 4 then (19,1) else
       (19,2)⟩,
   ⟨.inl 19,![2, 2, 0, 1],fun y =>
       if y = 41 then (19,0) else
       if y = 4 then (19,1) else
       (19,2)⟩,
   ⟨.inl 20,![0, 1, 2, 2],fun y =>
       if y = 43 then (20,0) else
       if y = 44 then (20,1) else
       (20,2)⟩,
   ⟨.inl 20,![2, 2, 0, 1],fun y =>
       if y = 43 then (20,0) else
       if y = 44 then (20,1) else
       (20,2)⟩,
   ⟨.inl 21,![0, 2, 1, 2],fun y =>
       if y = 45 then (21,0) else
       if y = 4 then (21,1) else
       (21,2)⟩,
   ⟨.inl 21,![2, 0, 2, 1],fun y =>
       if y = 45 then (21,0) else
       if y = 4 then (21,1) else
       (21,2)⟩,
   ⟨.inl 22,![0, 1, 2, 2],fun y =>
       if y = 47 then (22,0) else
       if y = 48 then (22,1) else
       (22,2)⟩,
   ⟨.inl 22,![2, 2, 0, 1],fun y =>
       if y = 47 then (22,0) else
       if y = 48 then (22,1) else
       (22,2)⟩,
   ⟨.inl 23,![0, 2, 1, 2],fun y =>
       if y = 50 then (23,0) else
       if y = 4 then (23,1) else
       (23,2)⟩,
   ⟨.inl 23,![2, 0, 2, 1],fun y =>
       if y = 50 then (23,0) else
       if y = 4 then (23,1) else
       (23,2)⟩,
   ⟨.inl 33,![0, 2, 1, 2],fun y =>
       if y = 61 then (33,0) else
       if y = 13 then (33,1) else
       (33,2)⟩,
   ⟨.inl 33,![2, 0, 2, 1],fun y =>
       if y = 61 then (33,0) else
       if y = 13 then (33,1) else
       (33,2)⟩,
   ⟨.inl 37,![0, 2, 1, 2],fun y =>
       if y = 66 then (37,0) else
       if y = 10 then (37,1) else
       (37,2)⟩,
   ⟨.inl 37,![2, 0, 2, 1],fun y =>
       if y = 66 then (37,0) else
       if y = 10 then (37,1) else
       (37,2)⟩,
   ⟨.inl 40,![0, 1, 2, 2],fun y =>
       if y = 17 then (40,0) else
       if y = 29 then (40,1) else
       (40,2)⟩,
   ⟨.inl 40,![2, 2, 0, 1],fun y =>
       if y = 17 then (40,0) else
       if y = 29 then (40,1) else
       (40,2)⟩,
   ⟨.inl 43,![0, 1, 2, 2],fun y =>
       if y = 27 then (43,0) else
       if y = 71 then (43,1) else
       (43,2)⟩,
   ⟨.inl 43,![2, 2, 0, 1],fun y =>
       if y = 27 then (43,0) else
       if y = 71 then (43,1) else
       (43,2)⟩,
   ⟨.inl 50,![0, 2, 1, 2],fun y =>
       if y = 74 then (50,0) else
       if y = 75 then (50,1) else
       (50,2)⟩,
   ⟨.inl 50,![2, 0, 2, 1],fun y =>
       if y = 74 then (50,0) else
       if y = 75 then (50,1) else
       (50,2)⟩,
   ⟨.inl 52,![0, 1, 2, 2],fun y =>
       if y = 79 then (52,0) else
       if y = 80 then (52,1) else
       (52,2)⟩,
   ⟨.inl 52,![2, 2, 0, 1],fun y =>
       if y = 79 then (52,0) else
       if y = 80 then (52,1) else
       (52,2)⟩,
   ⟨.inl 24,![0, 2, 1, 2],fun y =>
       if y = 19 then (24,0) else
       (24,1)⟩,
   ⟨.inl 25,![0, 2, 1, 2],fun y =>
       if y = 19 then (25,0) else
       (25,1)⟩,
   ⟨.inl 26,![0, 2, 2, 1],fun y =>
       if y = 19 then (26,0) else
       (26,2)⟩,
   ⟨.inl 27,![0, 1, 2, 2],fun y =>
       if y = 43 then (27,0) else
       (27,2)⟩,
   ⟨.inl 28,![0, 2, 1, 2],fun y =>
       if y = 55 then (28,1) else
       (28,2)⟩,
   ⟨.inl 29,![0, 1, 2, 2],fun y =>
       if y = 56 then (29,0) else
       (29,1)⟩,
   ⟨.inl 30,![0, 1, 2, 2],fun y =>
       if y = 57 then (30,0) else
       (30,2)⟩,
   ⟨.inl 31,![0, 2, 1, 2],fun y =>
       if y = 58 then (31,1) else
       (31,2)⟩,
   ⟨.inl 32,![0, 2, 1, 2],fun y =>
       if y = 59 then (32,1) else
       (32,2)⟩,
   ⟨.inl 32,![2, 0, 2, 1],fun y =>
       if y = 59 then (32,1) else
       (32,2)⟩,
   ⟨.inl 34,![0, 1, 2, 2],fun y =>
       if y = 63 then (34,0) else
       (34,2)⟩,
   ⟨.inl 35,![0, 1, 2, 2],fun y =>
       if y = 64 then (35,0) else
       (35,2)⟩,
   ⟨.inl 36,![0, 1, 2, 2],fun y =>
       if y = 65 then (36,0) else
       (36,2)⟩,
   ⟨.inl 38,![0, 1, 2, 2],fun y =>
       if y = 35 then (38,0) else
       (38,1)⟩,
   ⟨.inl 39,![0, 2, 2, 1],fun y =>
       if y = 28 then (39,1) else
       (39,2)⟩,
   ⟨.inl 41,![0, 2, 2, 1],fun y =>
       if y = 63 then (41,0) else
       (41,2)⟩,
   ⟨.inl 42,![0, 2, 1, 2],fun y =>
       if y = 31 then (42,0) else
       (42,1)⟩,
   ⟨.inl 44,![0, 2, 1, 2],fun y =>
       if y = 10 then (44,1) else
       (44,2)⟩,
   ⟨.inl 45,![0, 1, 2, 2],fun y =>
       if y = 17 then (45,0) else
       (45,1)⟩,
   ⟨.inl 46,![0, 1, 2, 2],fun y =>
       if y = 17 then (46,0) else
       (46,1)⟩,
   ⟨.inl 47,![0, 1, 2, 2],fun y =>
       if y = 27 then (47,0) else
       (47,2)⟩,
   ⟨.inl 48,![0, 2, 1, 2],fun y =>
       if y = 72 then (48,1) else
       (48,2)⟩,
   ⟨.inl 49,![0, 1, 2, 2],fun y =>
       if y = 73 then (49,0) else
       (49,1)⟩,
   ⟨.inl 51,![0, 1, 2, 2],fun y =>
       if y = 77 then (51,0) else
       (51,1)⟩,
   ⟨.inl 51,![2, 2, 0, 1],fun y =>
       if y = 77 then (51,0) else
       (51,1)⟩,
   ⟨.inl 53,![0, 2, 1, 2],fun y =>
       if y = 79 then (53,0) else
       (53,1)⟩,
   ⟨.inl 54,![0, 2, 1, 2],fun y =>
       if y = 83 then (54,1) else
       (54,2)⟩,
   ⟨.inl 55,![0, 2, 2, 1],fun y =>
       if y = 64 then (55,0) else
       (55,2)⟩,
   ⟨.inl 56,![0, 2, 1, 2],fun y =>
       if y = 41 then (56,0) else
       (56,1)⟩,
   ⟨.inr 0,![0, 1, 2, 2],fun y =>
       if y = 0 then (0,0) else
       if y = 3 then (18,0) else
       (2,0)⟩,
   ⟨.inr 0,![2, 2, 0, 1],fun y =>
       if y = 0 then (0,0) else
       if y = 3 then (18,0) else
       (2,0)⟩,
   ⟨.inr 1,![2, 2, 0, 1],fun y =>
       if y = 1 then (0,1) else
       if y = 4 then (23,1) else
       (2,1)⟩,
   ⟨.inr 1,![0, 1, 2, 2],fun y =>
       if y = 1 then (0,1) else
       if y = 4 then (23,1) else
       if y = 7 then (2,1) else
       (52,1)⟩,
   ⟨.inr 2,![0, 1, 2, 2],fun y =>
       if y = 2 then (0,2) else
       if y = 5 then (20,2) else
       if y = 8 then (2,2) else
       if y = 49 then (22,2) else
       (33,2)⟩,
   ⟨.inr 2,![2, 2, 0, 1],fun y =>
       if y = 2 then (0,2) else
       if y = 5 then (20,2) else
       if y = 8 then (2,2) else
       (50,2)⟩,
   ⟨.inr 4,![0, 1, 2, 2],fun y =>
       if y = 0 then (0,0) else
       if y = 73 then (49,0) else
       (53,0)⟩,
   ⟨.inr 5,![2, 2, 0, 1],fun y =>
       if y = 0 then (0,0) else
       if y = 35 then (38,0) else
       (49,0)⟩,
   ⟨.inr 6,![0, 1, 2, 2],fun y =>
       if y = 0 then (0,0) else
       if y = 27 then (47,0) else
       (29,0)⟩,
   ⟨.inr 7,![0, 1, 2, 2],fun y =>
       if y = 0 then (0,0) else
       if y = 64 then (55,0) else
       (50,0)⟩,
   ⟨.inr 7,![2, 2, 0, 1],fun y =>
       if y = 0 then (0,0) else
       if y = 47 then (22,0) else
       if y = 64 then (55,0) else
       (51,0)⟩,
   ⟨.inr 9,![2, 2, 0, 1],fun y =>
       if y = 0 then (0,0) else
       if y = 17 then (46,0) else
       (29,0)⟩,
   ⟨.inr 10,![0, 1, 2, 2],fun y =>
       if y = 0 then (0,0) else
       if y = 61 then (33,0) else
       (41,0)⟩,
   ⟨.inr 10,![2, 2, 0, 1],fun y =>
       if y = 0 then (0,0) else
       if y = 15 then (6,0) else
       (41,0)⟩,
   ⟨.inr 12,![0, 1, 2, 2],fun y =>
       if y = 0 then (0,0) else
       if y = 43 then (27,0) else
       (30,0)⟩,
   ⟨.inr 12,![2, 2, 0, 1],fun y =>
       if y = 0 then (0,0) else
       if y = 43 then (27,0) else
       (21,0)⟩,
   ⟨.inr 13,![0, 1, 2, 2],fun y =>
       if y = 0 then (0,0) else
       if y = 65 then (36,0) else
       (37,0)⟩,
   ⟨.inr 13,![2, 2, 0, 1],fun y =>
       if y = 0 then (0,0) else
       if y = 9 then (3,0) else
       if y = 57 then (30,0) else
       (36,0)⟩,
   ⟨.inr 14,![0, 1, 2, 2],fun y =>
       if y = 0 then (0,0) else
       if y = 37 then (17,0) else
       (51,0)⟩,
   ⟨.inr 15,![0, 1, 2, 2],fun y =>
       if y = 0 then (0,0) else
       if y = 47 then (22,0) else
       (23,0)⟩,
   ⟨.inr 16,![0, 1, 2, 2],fun y =>
       if y = 1 then (0,1) else
       if y = 48 then (22,1) else
       if y = 58 then (31,1) else
       (32,1)⟩,
   ⟨.inr 16,![2, 2, 0, 1],fun y =>
       if y = 1 then (0,1) else
       if y = 48 then (22,1) else
       if y = 55 then (28,1) else
       if y = 72 then (48,1) else
       (50,1)⟩,
   ⟨.inr 17,![0, 1, 2, 2],fun y =>
       if y = 1 then (0,1) else
       if y = 38 then (17,1) else
       (52,1)⟩,
   ⟨.inr 17,![2, 2, 0, 1],fun y =>
       if y = 1 then (0,1) else
       if y = 38 then (17,1) else
       (53,1)⟩,
   ⟨.inr 18,![0, 1, 2, 2],fun y =>
       if y = 1 then (0,1) else
       if y = 29 then (40,1) else
       (42,1)⟩,
   ⟨.inr 20,![0, 1, 2, 2],fun y =>
       if y = 1 then (0,1) else
       if y = 10 then (44,1) else
       (4,1)⟩,
   ⟨.inr 20,![2, 2, 0, 1],fun y =>
       if y = 1 then (0,1) else
       if y = 10 then (44,1) else
       if y = 52 then (24,1) else
       (31,1)⟩,
   ⟨.inr 21,![2, 2, 0, 1],fun y =>
       if y = 1 then (0,1) else
       if y = 13 then (33,1) else
       (32,1)⟩,
   ⟨.inr 22,![0, 1, 2, 2],fun y =>
       if y = 1 then (0,1) else
       if y = 23 then (45,1) else
       (24,1)⟩,
   ⟨.inr 22,![2, 2, 0, 1],fun y =>
       if y = 1 then (0,1) else
       if y = 23 then (45,1) else
       if y = 53 then (25,1) else
       (51,1)⟩,
   ⟨.inr 23,![0, 1, 2, 2],fun y =>
       if y = 1 then (0,1) else
       if y = 25 then (46,1) else
       if y = 53 then (25,1) else
       (28,1)⟩,
   ⟨.inr 25,![0, 1, 2, 2],fun y =>
       if y = 1 then (0,1) else
       if y = 39 then (18,1) else
       if y = 83 then (54,1) else
       (56,1)⟩,
   ⟨.inr 25,![2, 2, 0, 1],fun y =>
       if y = 1 then (0,1) else
       if y = 39 then (18,1) else
       (56,1)⟩,
   ⟨.inr 26,![0, 1, 2, 2],fun y =>
       if y = 1 then (0,1) else
       if y = 72 then (48,1) else
       (53,1)⟩,
   ⟨.inr 26,![2, 2, 0, 1],fun y =>
       if y = 1 then (0,1) else
       if y = 33 then (15,1) else
       (54,1)⟩,
   ⟨.inr 27,![0, 1, 2, 2],fun y =>
       if y = 1 then (0,1) else
       if y = 75 then (50,1) else
       (51,1)⟩,
   ⟨.inr 27,![2, 2, 0, 1],fun y =>
       if y = 1 then (0,1) else
       if y = 70 then (42,1) else
       (43,1)⟩,
   ⟨.inr 29,![2, 2, 0, 1],fun y =>
       if y = 2 then (0,2) else
       if y = 32 then (14,2) else
       (41,2)⟩,
   ⟨.inr 30,![2, 2, 0, 1],fun y =>
       if y = 2 then (0,2) else
       if y = 46 then (30,2) else
       (32,2)⟩,
   ⟨.inr 32,![0, 1, 2, 2],fun y =>
       if y = 2 then (0,2) else
       if y = 34 then (27,2) else
       (26,2)⟩,
   ⟨.inr 33,![0, 1, 2, 2],fun y =>
       if y = 2 then (0,2) else
       if y = 30 then (43,2) else
       (41,2)⟩,
   ⟨.inr 34,![0, 1, 2, 2],fun y =>
       if y = 2 then (0,2) else
       if y = 20 then (8,2) else
       (9,2)⟩,
   ⟨.inr 34,![2, 2, 0, 1],fun y =>
       if y = 2 then (0,2) else
       if y = 22 then (9,2) else
       (26,2)⟩,
   ⟨.inr 35,![0, 1, 2, 2],fun y =>
       if y = 2 then (0,2) else
       if y = 18 then (54,2) else
       (39,2)⟩,
   ⟨.inr 37,![0, 1, 2, 2],fun y =>
       if y = 2 then (0,2) else
       if y = 14 then (5,2) else
       (28,2)⟩,
   ⟨.inr 37,![2, 2, 0, 1],fun y =>
       if y = 2 then (0,2) else
       if y = 16 then (28,2) else
       (33,2)⟩,
   ⟨.inr 38,![0, 1, 2, 2],fun y =>
       if y = 2 then (0,2) else
       if y = 24 then (36,2) else
       (50,2)⟩,
   ⟨.inr 40,![0, 1, 2, 2],fun y =>
       if y = 2 then (0,2) else
       if y = 40 then (18,2) else
       (55,2)⟩,
   ⟨.inr 40,![2, 2, 0, 1],fun y =>
       if y = 2 then (0,2) else
       if y = 42 then (19,2) else
       (55,2)⟩,
   ⟨.inr 41,![0, 1, 2, 2],fun y =>
       if y = 2 then (0,2) else
       if y = 51 then (23,2) else
       (32,2)⟩,
   ⟨.inr 41,![2, 2, 0, 1],fun y =>
       if y = 2 then (0,2) else
       if y = 67 then (39,2) else
       (40,2)⟩,
   ⟨.inr 3,![0, 1, 2, 2],fun y =>
       if y = 0 then (0,0) else
       (56,0)⟩,
   ⟨.inr 8,![0, 1, 2, 2],fun y =>
       if y = 0 then (0,0) else
       (26,0)⟩,
   ⟨.inr 11,![0, 1, 2, 2],fun y =>
       if y = 0 then (0,0) else
       (42,0)⟩,
   ⟨.inr 19,![0, 1, 2, 2],fun y =>
       if y = 1 then (0,1) else
       (49,1)⟩,
   ⟨.inr 24,![0, 1, 2, 2],fun y =>
       if y = 1 then (0,1) else
       (39,1)⟩,
   ⟨.inr 28,![2, 2, 0, 1],fun y =>
       if y = 1 then (0,1) else
       (20,1)⟩,
   ⟨.inr 29,![0, 1, 2, 2],fun y =>
       if y = 2 then (0,2) else
       (52,2)⟩,
   ⟨.inr 31,![0, 1, 2, 2],fun y =>
       if y = 2 then (0,2) else
       (37,2)⟩,
   ⟨.inr 36,![0, 1, 2, 2],fun y =>
       if y = 2 then (0,2) else
       (31,2)⟩,
   ⟨.inr 39,![0, 1, 2, 2],fun y =>
       if y = 2 then (0,2) else
       (47,2)⟩]

def witness : Fin 150 → Clip.Origin 57 42 86 := fun i => sources.get ⟨i.val,i.isLt⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem supplied : Clip.supplied scheme find = true := by decide

theorem permits : Clip.permits scheme guide = true := by decide

private theorem stepEnough0 :
    (((Wire.rules table Wire57.plan).drop 0).take 96).all
      (Clip.entails scheme guide) = true := by decide

private theorem stepEnough96 :
    (((Wire.rules table Wire57.plan).drop 96).take 96).all
      (Clip.entails scheme guide) = true := by decide

private theorem stepEnough192 :
    (((Wire.rules table Wire57.plan).drop 192).take 96).all
      (Clip.entails scheme guide) = true := by decide

private theorem stepEnough288 :
    (((Wire.rules table Wire57.plan).drop 288).take 96).all
      (Clip.entails scheme guide) = true := by decide

private theorem stepEnough384 :
    (((Wire.rules table Wire57.plan).drop 384).take 96).all
      (Clip.entails scheme guide) = true := by decide

private theorem stepEnough480 :
    (((Wire.rules table Wire57.plan).drop 480).take 96).all
      (Clip.entails scheme guide) = true := by decide

private theorem stepEnough576 :
    (((Wire.rules table Wire57.plan).drop 576).take 96).all
      (Clip.entails scheme guide) = true := by decide

private theorem stepEnough672 :
    (((Wire.rules table Wire57.plan).drop 672).take 96).all
      (Clip.entails scheme guide) = true := by decide

private theorem stepEnough768 :
    ((Wire.rules table Wire57.plan).drop 768).all
      (Clip.entails scheme guide) = true := by decide

theorem enough : Clip.enough scheme guide table Wire57.plan = true := by
  change ((Wire.rules table Wire57.plan).drop 0).all (Clip.entails scheme guide) = true
  refine Clip.sublist 0 96 stepEnough0 ?_
  refine Clip.sublist 96 96 stepEnough96 ?_
  refine Clip.sublist 192 96 stepEnough192 ?_
  refine Clip.sublist 288 96 stepEnough288 ?_
  refine Clip.sublist 384 96 stepEnough384 ?_
  refine Clip.sublist 480 96 stepEnough480 ?_
  refine Clip.sublist 576 96 stepEnough576 ?_
  refine Clip.sublist 672 96 stepEnough672 ?_
  exact stepEnough768

private theorem stepHonest0 :
    (((Clip.rules scheme).drop 0).take 96).all
      (Clip.certifies table Wire57.plan witness) = true := by decide

private theorem stepHonest96 :
    (((Clip.rules scheme).drop 96).take 96).all
      (Clip.certifies table Wire57.plan witness) = true := by decide

private theorem stepHonest192 :
    (((Clip.rules scheme).drop 192).take 96).all
      (Clip.certifies table Wire57.plan witness) = true := by decide

private theorem stepHonest288 :
    (((Clip.rules scheme).drop 288).take 96).all
      (Clip.certifies table Wire57.plan witness) = true := by decide

private theorem stepHonest384 :
    (((Clip.rules scheme).drop 384).take 96).all
      (Clip.certifies table Wire57.plan witness) = true := by decide

private theorem stepHonest480 :
    ((Clip.rules scheme).drop 480).all
      (Clip.certifies table Wire57.plan witness) = true := by decide

theorem honest : Clip.honest table Wire57.plan scheme witness = true := by
  change ((Clip.rules scheme).drop 0).all (Clip.certifies table Wire57.plan witness) = true
  refine Clip.sublist 0 96 stepHonest0 ?_
  refine Clip.sublist 96 96 stepHonest96 ?_
  refine Clip.sublist 192 96 stepHonest192 ?_
  refine Clip.sublist 288 96 stepHonest288 ?_
  refine Clip.sublist 384 96 stepHonest384 ?_
  exact stepHonest480

theorem count : (Clip.rules scheme).length = 424 := by decide

theorem sizes :
    game.nX = 150 ∧ game.nY = 86 ∧ game.nA = 3 ∧ game.nB = 2 ∧
    game.weights.length ≤ 424 := by
  refine ⟨rfl,rfl,rfl,rfl,(Clip.spec scheme).mass.le.trans ?_⟩
  exact (Rule.mass _ _ _).trans count.le

theorem commuting : game.coValue = 1 := by
  obtain ⟨G,_,⟨t⟩⟩ := Crest.solution
  exact Clip.perfect honest Wire57.valid t.base.nontrivial t.base.involution t.base.central
    (magic t) (fits t)

theorem threshold {r : ℕ} (h : ¬ Crown.Witness (Crown.tiny r)) :
    game.qValue ≤ 1 - Crown.tiny (Clip.bits r 11 9) :=
  Clip.sound supplied permits enough Wire57.usable canRead (by norm_num) (by rw [count]; decide) h

theorem separation :
    game.coValue = 1 ∧ game.qValue ≤ 1 - (1/2:ℝ)^1235 ∧ game.qValue < 1 := by
  have z := threshold Crown.no_balanced
  rw [show Clip.bits 568 11 9 = 1235 by decide] at z
  exact ⟨commuting,z,z.trans_lt (sub_lt_self _ (Crown.tiny_pos _))⟩

#print axioms supplied
#print axioms permits
#print axioms enough
#print axioms honest
#print axioms sizes
#print axioms separation

end MIPStar.Connes.Clip57
