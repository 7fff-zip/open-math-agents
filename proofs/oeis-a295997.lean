import OMAStatements.S_oeis_a295997
import Mathlib

/-!
# The values of A295997 are exactly A108574

Every a(n) is at most 561, since 561 is a Carmichael number. For each composite k <= 561 outside
A108574 the table gives a smaller composite j such that d^k = d (mod k) implies d^j = d (mod j)
for every d (checked on residues modulo j when j divides k, using the periodicity of powers
modulo j, and on residues modulo a common multiple otherwise), so k is never the least admissible
value. Conversely, for each term v of A108574 a prime p is listed with a(p) = v: the divisors of
p are 1 and p, and p^c differs from p modulo every composite c < v. All finite checks run in the
kernel.
-/

namespace OMA.P_oeis_a295997

open OMA.S_oeis_a295997

/-- Composite test: some `t` with `2 <= t < c` divides `c`. -/
def compB (c : ℕ) : Bool := (List.range c).any (fun t => decide (2 ≤ t) && c % t == 0)

/-- Check of a reduction entry `(k, j, m)`: `j < k` is composite, `j` divides `m * k`, and every
residue `r` modulo `m * k` with `r ^ k = r (mod k)` has `r ^ j = r (mod j)`. -/
def checkB (x : ℕ × ℕ × ℕ) : Bool :=
  decide (x.2.1 < x.1) && decide (0 < x.2.2) && compB x.2.1 && (x.2.2 * x.1) % x.2.1 == 0 &&
    (List.range (x.2.2 * x.1)).all (fun r =>
      !((r % x.1) ^ x.1 % x.1 == r % x.1) || (r % x.2.1) ^ x.2.1 % x.2.1 == r % x.2.1)

/-- The classification table: entry `(c, t, m, A, P)` for each `c < 562`, in order. Tag `t = 0`:
`c <= 1`; `t = 1`: `c` is prime; `t = 2`: `c` is in A108574; otherwise `t` is a composite `j < c`
such that `d ^ c = d (mod c)` implies `d ^ j = d (mod j)`. When `m = 0`, `j` divides `c` and the
implication is checked on residues modulo `j`, using that powers modulo `j` are periodic with
period `P` from exponent `A` on; otherwise it is checked on residues modulo `m * c`. -/
def M : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (2, 1, 0, 0, 0), (3, 1, 0, 0, 0), (4, 2, 0, 0, 0),
   (5, 1, 0, 0, 0), (6, 2, 0, 0, 0), (7, 1, 0, 0, 0), (8, 4, 0, 2, 2), (9, 2, 0, 0, 0),
   (10, 2, 0, 0, 0), (11, 1, 0, 0, 0), (12, 4, 0, 2, 2), (13, 1, 0, 0, 0), (14, 2, 0, 0, 0),
   (15, 2, 0, 0, 0), (16, 4, 0, 2, 2), (17, 1, 0, 0, 0), (18, 6, 0, 1, 2), (19, 1, 0, 0, 0),
   (20, 4, 0, 2, 2), (21, 2, 0, 0, 0), (22, 2, 0, 0, 0), (23, 1, 0, 0, 0), (24, 4, 0, 2, 2),
   (25, 2, 0, 0, 0), (26, 2, 0, 0, 0), (27, 9, 0, 2, 6), (28, 4, 0, 2, 2), (29, 1, 0, 0, 0),
   (30, 6, 0, 1, 2), (31, 1, 0, 0, 0), (32, 4, 0, 2, 2), (33, 2, 0, 0, 0), (34, 2, 0, 0, 0),
   (35, 15, 3, 0, 0), (36, 4, 0, 2, 2), (37, 1, 0, 0, 0), (38, 2, 0, 0, 0), (39, 2, 0, 0, 0),
   (40, 4, 0, 2, 2), (41, 1, 0, 0, 0), (42, 6, 0, 1, 2), (43, 1, 0, 0, 0), (44, 4, 0, 2, 2),
   (45, 9, 0, 2, 6), (46, 2, 0, 0, 0), (47, 1, 0, 0, 0), (48, 4, 0, 2, 2), (49, 2, 0, 0, 0),
   (50, 10, 0, 1, 4), (51, 2, 0, 0, 0), (52, 4, 0, 2, 2), (53, 1, 0, 0, 0), (54, 6, 0, 1, 2),
   (55, 15, 3, 0, 0), (56, 4, 0, 2, 2), (57, 2, 0, 0, 0), (58, 2, 0, 0, 0), (59, 1, 0, 0, 0),
   (60, 4, 0, 2, 2), (61, 1, 0, 0, 0), (62, 2, 0, 0, 0), (63, 9, 0, 2, 6), (64, 4, 0, 2, 2),
   (65, 2, 0, 0, 0), (66, 6, 0, 1, 2), (67, 1, 0, 0, 0), (68, 4, 0, 2, 2), (69, 2, 0, 0, 0),
   (70, 10, 0, 1, 4), (71, 1, 0, 0, 0), (72, 4, 0, 2, 2), (73, 1, 0, 0, 0), (74, 2, 0, 0, 0),
   (75, 15, 0, 1, 4), (76, 4, 0, 2, 2), (77, 21, 3, 0, 0), (78, 6, 0, 1, 2), (79, 1, 0, 0, 0),
   (80, 4, 0, 2, 2), (81, 9, 0, 2, 6), (82, 2, 0, 0, 0), (83, 1, 0, 0, 0), (84, 4, 0, 2, 2),
   (85, 2, 0, 0, 0), (86, 2, 0, 0, 0), (87, 2, 0, 0, 0), (88, 4, 0, 2, 2), (89, 1, 0, 0, 0),
   (90, 6, 0, 1, 2), (91, 2, 0, 0, 0), (92, 4, 0, 2, 2), (93, 2, 0, 0, 0), (94, 2, 0, 0, 0),
   (95, 15, 3, 0, 0), (96, 4, 0, 2, 2), (97, 1, 0, 0, 0), (98, 14, 0, 1, 6), (99, 9, 0, 2, 6),
   (100, 4, 0, 2, 2), (101, 1, 0, 0, 0), (102, 6, 0, 1, 2), (103, 1, 0, 0, 0), (104, 4, 0, 2, 2),
   (105, 21, 0, 1, 6), (106, 2, 0, 0, 0), (107, 1, 0, 0, 0), (108, 4, 0, 2, 2),
   (109, 1, 0, 0, 0), (110, 10, 0, 1, 4), (111, 2, 0, 0, 0), (112, 4, 0, 2, 2),
   (113, 1, 0, 0, 0), (114, 6, 0, 1, 2), (115, 15, 3, 0, 0), (116, 4, 0, 2, 2),
   (117, 9, 0, 2, 6), (118, 2, 0, 0, 0), (119, 21, 3, 0, 0), (120, 4, 0, 2, 2),
   (121, 2, 0, 0, 0), (122, 2, 0, 0, 0), (123, 2, 0, 0, 0), (124, 4, 0, 2, 2),
   (125, 25, 0, 2, 20), (126, 6, 0, 1, 2), (127, 1, 0, 0, 0), (128, 4, 0, 2, 2),
   (129, 2, 0, 0, 0), (130, 10, 0, 1, 4), (131, 1, 0, 0, 0), (132, 4, 0, 2, 2),
   (133, 2, 0, 0, 0), (134, 2, 0, 0, 0), (135, 9, 0, 2, 6), (136, 4, 0, 2, 2), (137, 1, 0, 0, 0),
   (138, 6, 0, 1, 2), (139, 1, 0, 0, 0), (140, 4, 0, 2, 2), (141, 2, 0, 0, 0), (142, 2, 0, 0, 0),
   (143, 33, 3, 0, 0), (144, 4, 0, 2, 2), (145, 2, 0, 0, 0), (146, 2, 0, 0, 0),
   (147, 21, 0, 1, 6), (148, 4, 0, 2, 2), (149, 1, 0, 0, 0), (150, 6, 0, 1, 2),
   (151, 1, 0, 0, 0), (152, 4, 0, 2, 2), (153, 9, 0, 2, 6), (154, 22, 0, 1, 10),
   (155, 15, 3, 0, 0), (156, 4, 0, 2, 2), (157, 1, 0, 0, 0), (158, 2, 0, 0, 0),
   (159, 2, 0, 0, 0), (160, 4, 0, 2, 2), (161, 21, 3, 0, 0), (162, 6, 0, 1, 2),
   (163, 1, 0, 0, 0), (164, 4, 0, 2, 2), (165, 33, 0, 1, 10), (166, 2, 0, 0, 0),
   (167, 1, 0, 0, 0), (168, 4, 0, 2, 2), (169, 2, 0, 0, 0), (170, 10, 0, 1, 4),
   (171, 9, 0, 2, 6), (172, 4, 0, 2, 2), (173, 1, 0, 0, 0), (174, 6, 0, 1, 2),
   (175, 25, 0, 2, 20), (176, 4, 0, 2, 2), (177, 2, 0, 0, 0), (178, 2, 0, 0, 0),
   (179, 1, 0, 0, 0), (180, 4, 0, 2, 2), (181, 1, 0, 0, 0), (182, 14, 0, 1, 6),
   (183, 2, 0, 0, 0), (184, 4, 0, 2, 2), (185, 2, 0, 0, 0), (186, 6, 0, 1, 2),
   (187, 33, 3, 0, 0), (188, 4, 0, 2, 2), (189, 9, 0, 2, 6), (190, 10, 0, 1, 4),
   (191, 1, 0, 0, 0), (192, 4, 0, 2, 2), (193, 1, 0, 0, 0), (194, 2, 0, 0, 0),
   (195, 15, 0, 1, 4), (196, 4, 0, 2, 2), (197, 1, 0, 0, 0), (198, 6, 0, 1, 2),
   (199, 1, 0, 0, 0), (200, 4, 0, 2, 2), (201, 2, 0, 0, 0), (202, 2, 0, 0, 0),
   (203, 21, 3, 0, 0), (204, 4, 0, 2, 2), (205, 2, 0, 0, 0), (206, 2, 0, 0, 0),
   (207, 9, 0, 2, 6), (208, 4, 0, 2, 2), (209, 33, 3, 0, 0), (210, 6, 0, 1, 2),
   (211, 1, 0, 0, 0), (212, 4, 0, 2, 2), (213, 2, 0, 0, 0), (214, 2, 0, 0, 0),
   (215, 15, 3, 0, 0), (216, 4, 0, 2, 2), (217, 2, 0, 0, 0), (218, 2, 0, 0, 0),
   (219, 2, 0, 0, 0), (220, 4, 0, 2, 2), (221, 65, 5, 0, 0), (222, 6, 0, 1, 2),
   (223, 1, 0, 0, 0), (224, 4, 0, 2, 2), (225, 9, 0, 2, 6), (226, 2, 0, 0, 0), (227, 1, 0, 0, 0),
   (228, 4, 0, 2, 2), (229, 1, 0, 0, 0), (230, 10, 0, 1, 4), (231, 21, 0, 1, 6),
   (232, 4, 0, 2, 2), (233, 1, 0, 0, 0), (234, 6, 0, 1, 2), (235, 15, 3, 0, 0),
   (236, 4, 0, 2, 2), (237, 2, 0, 0, 0), (238, 34, 0, 1, 16), (239, 1, 0, 0, 0),
   (240, 4, 0, 2, 2), (241, 1, 0, 0, 0), (242, 22, 0, 1, 10), (243, 9, 0, 2, 6),
   (244, 4, 0, 2, 2), (245, 49, 0, 2, 42), (246, 6, 0, 1, 2), (247, 91, 7, 0, 0),
   (248, 4, 0, 2, 2), (249, 2, 0, 0, 0), (250, 10, 0, 1, 4), (251, 1, 0, 0, 0),
   (252, 4, 0, 2, 2), (253, 33, 3, 0, 0), (254, 2, 0, 0, 0), (255, 15, 0, 1, 4),
   (256, 4, 0, 2, 2), (257, 1, 0, 0, 0), (258, 6, 0, 1, 2), (259, 2, 0, 0, 0), (260, 4, 0, 2, 2),
   (261, 9, 0, 2, 6), (262, 2, 0, 0, 0), (263, 1, 0, 0, 0), (264, 4, 0, 2, 2), (265, 2, 0, 0, 0),
   (266, 14, 0, 1, 6), (267, 2, 0, 0, 0), (268, 4, 0, 2, 2), (269, 1, 0, 0, 0),
   (270, 6, 0, 1, 2), (271, 1, 0, 0, 0), (272, 4, 0, 2, 2), (273, 21, 0, 1, 6),
   (274, 2, 0, 0, 0), (275, 25, 0, 2, 20), (276, 4, 0, 2, 2), (277, 1, 0, 0, 0),
   (278, 2, 0, 0, 0), (279, 9, 0, 2, 6), (280, 4, 0, 2, 2), (281, 1, 0, 0, 0), (282, 6, 0, 1, 2),
   (283, 1, 0, 0, 0), (284, 4, 0, 2, 2), (285, 57, 0, 1, 18), (286, 91, 7, 0, 0),
   (287, 21, 3, 0, 0), (288, 4, 0, 2, 2), (289, 2, 0, 0, 0), (290, 10, 0, 1, 4),
   (291, 2, 0, 0, 0), (292, 4, 0, 2, 2), (293, 1, 0, 0, 0), (294, 6, 0, 1, 2),
   (295, 15, 3, 0, 0), (296, 4, 0, 2, 2), (297, 9, 0, 2, 6), (298, 2, 0, 0, 0),
   (299, 39, 3, 0, 0), (300, 4, 0, 2, 2), (301, 2, 0, 0, 0), (302, 2, 0, 0, 0),
   (303, 2, 0, 0, 0), (304, 4, 0, 2, 2), (305, 2, 0, 0, 0), (306, 6, 0, 1, 2), (307, 1, 0, 0, 0),
   (308, 4, 0, 2, 2), (309, 2, 0, 0, 0), (310, 10, 0, 1, 4), (311, 1, 0, 0, 0),
   (312, 4, 0, 2, 2), (313, 1, 0, 0, 0), (314, 2, 0, 0, 0), (315, 9, 0, 2, 6), (316, 4, 0, 2, 2),
   (317, 1, 0, 0, 0), (318, 6, 0, 1, 2), (319, 33, 3, 0, 0), (320, 4, 0, 2, 2),
   (321, 2, 0, 0, 0), (322, 46, 0, 1, 22), (323, 51, 3, 0, 0), (324, 4, 0, 2, 2),
   (325, 25, 0, 2, 20), (326, 2, 0, 0, 0), (327, 2, 0, 0, 0), (328, 4, 0, 2, 2),
   (329, 21, 3, 0, 0), (330, 6, 0, 1, 2), (331, 1, 0, 0, 0), (332, 4, 0, 2, 2),
   (333, 9, 0, 2, 6), (334, 2, 0, 0, 0), (335, 15, 3, 0, 0), (336, 4, 0, 2, 2),
   (337, 1, 0, 0, 0), (338, 26, 0, 1, 12), (339, 2, 0, 0, 0), (340, 4, 0, 2, 2),
   (341, 2, 0, 0, 0), (342, 6, 0, 1, 2), (343, 49, 0, 2, 42), (344, 4, 0, 2, 2),
   (345, 69, 0, 1, 22), (346, 2, 0, 0, 0), (347, 1, 0, 0, 0), (348, 4, 0, 2, 2),
   (349, 1, 0, 0, 0), (350, 10, 0, 1, 4), (351, 9, 0, 2, 6), (352, 4, 0, 2, 2),
   (353, 1, 0, 0, 0), (354, 6, 0, 1, 2), (355, 15, 3, 0, 0), (356, 4, 0, 2, 2),
   (357, 21, 0, 1, 6), (358, 2, 0, 0, 0), (359, 1, 0, 0, 0), (360, 4, 0, 2, 2),
   (361, 2, 0, 0, 0), (362, 2, 0, 0, 0), (363, 33, 0, 1, 10), (364, 4, 0, 2, 2),
   (365, 2, 0, 0, 0), (366, 6, 0, 1, 2), (367, 1, 0, 0, 0), (368, 4, 0, 2, 2), (369, 9, 0, 2, 6),
   (370, 10, 0, 1, 4), (371, 21, 3, 0, 0), (372, 4, 0, 2, 2), (373, 1, 0, 0, 0),
   (374, 22, 0, 1, 10), (375, 15, 0, 1, 4), (376, 4, 0, 2, 2), (377, 65, 5, 0, 0),
   (378, 6, 0, 1, 2), (379, 1, 0, 0, 0), (380, 4, 0, 2, 2), (381, 2, 0, 0, 0), (382, 2, 0, 0, 0),
   (383, 1, 0, 0, 0), (384, 4, 0, 2, 2), (385, 33, 3, 0, 0), (386, 2, 0, 0, 0),
   (387, 9, 0, 2, 6), (388, 4, 0, 2, 2), (389, 1, 0, 0, 0), (390, 6, 0, 1, 2),
   (391, 51, 3, 0, 0), (392, 4, 0, 2, 2), (393, 2, 0, 0, 0), (394, 2, 0, 0, 0),
   (395, 15, 3, 0, 0), (396, 4, 0, 2, 2), (397, 1, 0, 0, 0), (398, 2, 0, 0, 0),
   (399, 21, 0, 1, 6), (400, 4, 0, 2, 2), (401, 1, 0, 0, 0), (402, 6, 0, 1, 2),
   (403, 91, 7, 0, 0), (404, 4, 0, 2, 2), (405, 9, 0, 2, 6), (406, 58, 0, 1, 28),
   (407, 33, 3, 0, 0), (408, 4, 0, 2, 2), (409, 1, 0, 0, 0), (410, 10, 0, 1, 4),
   (411, 2, 0, 0, 0), (412, 4, 0, 2, 2), (413, 21, 3, 0, 0), (414, 6, 0, 1, 2),
   (415, 15, 3, 0, 0), (416, 4, 0, 2, 2), (417, 2, 0, 0, 0), (418, 22, 0, 1, 10),
   (419, 1, 0, 0, 0), (420, 4, 0, 2, 2), (421, 1, 0, 0, 0), (422, 2, 0, 0, 0), (423, 9, 0, 2, 6),
   (424, 4, 0, 2, 2), (425, 25, 0, 2, 20), (426, 6, 0, 1, 2), (427, 2, 0, 0, 0),
   (428, 4, 0, 2, 2), (429, 33, 0, 1, 10), (430, 10, 0, 1, 4), (431, 1, 0, 0, 0),
   (432, 4, 0, 2, 2), (433, 1, 0, 0, 0), (434, 14, 0, 1, 6), (435, 15, 0, 1, 4),
   (436, 4, 0, 2, 2), (437, 57, 3, 0, 0), (438, 6, 0, 1, 2), (439, 1, 0, 0, 0),
   (440, 4, 0, 2, 2), (441, 9, 0, 2, 6), (442, 34, 0, 1, 16), (443, 1, 0, 0, 0),
   (444, 4, 0, 2, 2), (445, 2, 0, 0, 0), (446, 2, 0, 0, 0), (447, 2, 0, 0, 0), (448, 4, 0, 2, 2),
   (449, 1, 0, 0, 0), (450, 6, 0, 1, 2), (451, 2, 0, 0, 0), (452, 4, 0, 2, 2), (453, 2, 0, 0, 0),
   (454, 2, 0, 0, 0), (455, 35, 0, 1, 12), (456, 4, 0, 2, 2), (457, 1, 0, 0, 0),
   (458, 2, 0, 0, 0), (459, 9, 0, 2, 6), (460, 4, 0, 2, 2), (461, 1, 0, 0, 0), (462, 6, 0, 1, 2),
   (463, 1, 0, 0, 0), (464, 4, 0, 2, 2), (465, 93, 0, 1, 30), (466, 2, 0, 0, 0),
   (467, 1, 0, 0, 0), (468, 4, 0, 2, 2), (469, 2, 0, 0, 0), (470, 10, 0, 1, 4),
   (471, 2, 0, 0, 0), (472, 4, 0, 2, 2), (473, 33, 3, 0, 0), (474, 6, 0, 1, 2),
   (475, 25, 0, 2, 20), (476, 4, 0, 2, 2), (477, 9, 0, 2, 6), (478, 2, 0, 0, 0),
   (479, 1, 0, 0, 0), (480, 4, 0, 2, 2), (481, 2, 0, 0, 0), (482, 2, 0, 0, 0),
   (483, 21, 0, 1, 6), (484, 4, 0, 2, 2), (485, 2, 0, 0, 0), (486, 6, 0, 1, 2),
   (487, 1, 0, 0, 0), (488, 4, 0, 2, 2), (489, 2, 0, 0, 0), (490, 10, 0, 1, 4),
   (491, 1, 0, 0, 0), (492, 4, 0, 2, 2), (493, 85, 5, 0, 0), (494, 26, 0, 1, 12),
   (495, 9, 0, 2, 6), (496, 4, 0, 2, 2), (497, 21, 3, 0, 0), (498, 6, 0, 1, 2),
   (499, 1, 0, 0, 0), (500, 4, 0, 2, 2), (501, 2, 0, 0, 0), (502, 2, 0, 0, 0), (503, 1, 0, 0, 0),
   (504, 4, 0, 2, 2), (505, 2, 0, 0, 0), (506, 46, 0, 1, 22), (507, 39, 0, 1, 12),
   (508, 4, 0, 2, 2), (509, 1, 0, 0, 0), (510, 6, 0, 1, 2), (511, 2, 0, 0, 0), (512, 4, 0, 2, 2),
   (513, 9, 0, 2, 6), (514, 2, 0, 0, 0), (515, 15, 3, 0, 0), (516, 4, 0, 2, 2),
   (517, 33, 3, 0, 0), (518, 14, 0, 1, 6), (519, 2, 0, 0, 0), (520, 4, 0, 2, 2),
   (521, 1, 0, 0, 0), (522, 6, 0, 1, 2), (523, 1, 0, 0, 0), (524, 4, 0, 2, 2),
   (525, 21, 0, 1, 6), (526, 2, 0, 0, 0), (527, 51, 3, 0, 0), (528, 4, 0, 2, 2),
   (529, 2, 0, 0, 0), (530, 10, 0, 1, 4), (531, 9, 0, 2, 6), (532, 4, 0, 2, 2),
   (533, 65, 5, 0, 0), (534, 6, 0, 1, 2), (535, 15, 3, 0, 0), (536, 4, 0, 2, 2),
   (537, 2, 0, 0, 0), (538, 2, 0, 0, 0), (539, 49, 0, 2, 42), (540, 4, 0, 2, 2),
   (541, 1, 0, 0, 0), (542, 2, 0, 0, 0), (543, 2, 0, 0, 0), (544, 4, 0, 2, 2), (545, 2, 0, 0, 0),
   (546, 6, 0, 1, 2), (547, 1, 0, 0, 0), (548, 4, 0, 2, 2), (549, 9, 0, 2, 6),
   (550, 10, 0, 1, 4), (551, 57, 3, 0, 0), (552, 4, 0, 2, 2), (553, 2, 0, 0, 0),
   (554, 2, 0, 0, 0), (555, 15, 0, 1, 4), (556, 4, 0, 2, 2), (557, 1, 0, 0, 0),
   (558, 6, 0, 1, 2), (559, 91, 7, 0, 0), (560, 4, 0, 2, 2), (561, 2, 0, 0, 0)]

/-- The primes below 562. -/
def primesL : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
   307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
   421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
   547, 557]

/-- Check of a divisor-mode entry `(k, j, A, P)`: `j < k` is composite and divides `k`, the
powers modulo `j` have period `P` from exponent `A` on, and every residue `s` modulo `j` with
`s ^ k = s (mod j)` has `s ^ j = s (mod j)`. -/
def dchk (k j A P : ℕ) : Bool :=
  decide (j < k) && compB j && k % j == 0 && decide (0 < P) && decide (A ≤ k) &&
    (List.range j).all (fun s => s ^ (A + P) % j == s ^ A % j) &&
    (List.range j).all (fun s => !(s ^ (A + (k - A) % P) % j == s) || s ^ j % j == s)

/-- Check of one entry of `M`. -/
def mchk (e : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  if e.2.1 = 0 then decide (e.1 ≤ 1) else if e.2.1 = 1 then primesL.contains e.1
  else if e.2.1 = 2 then A108574.contains e.1
  else if e.2.2.1 = 0 then dchk e.1 e.2.1 e.2.2.2.1 e.2.2.2.2 else checkB (e.1, e.2.1, e.2.2.1)

/-- Check of a witness `(v, p)`: `v < 562` is composite, `p ^ v = p (mod v)`, and `p ^ c` differs
from `p` modulo every `c < v` with tag at least 2 in `M`. -/
def wchk (x : ℕ × ℕ) : Bool :=
  decide (x.1 < 562) && compB x.1 && (x.2 % x.1) ^ x.1 % x.1 == x.2 % x.1 &&
    (M.take x.1).all (fun e => decide (e.2.1 ≤ 1) || (x.2 % e.1) ^ e.1 % e.1 != x.2 % e.1)

/-- Witness primes: `a p = v` for each entry `(v, p)`. -/
def W : List (ℕ × ℕ) :=
  [(4, 5), (6, 3), (9, 71), (10, 11), (14, 239), (15, 59), (21, 83), (22, 23), (25, 443),
   (26, 8087), (33, 263), (34, 6563), (38, 1103), (39, 2027), (46, 47), (49, 227), (51, 3467),
   (57, 1823), (58, 4583), (62, 8123), (65, 983), (69, 14627), (74, 11027), (82, 5987),
   (85, 4127), (86, 40163), (87, 347), (91, 563), (93, 17483), (94, 20963), (106, 22367),
   (111, 43067), (118, 57467), (121, 34283), (122, 451523), (123, 180563), (129, 66047),
   (133, 7247), (134, 285287), (141, 175403), (142, 244667), (145, 6827), (146, 85703),
   (158, 50087), (159, 138647), (166, 2227223), (169, 18947), (177, 111863), (178, 190283),
   (183, 191783), (185, 1523), (194, 1703903), (201, 86027), (202, 1844867), (205, 14423),
   (206, 164183), (213, 308423), (214, 479147), (217, 40883), (218, 369947), (219, 169067),
   (226, 137183), (237, 337487), (249, 357563), (254, 965963), (259, 161627), (262, 192047),
   (265, 98663), (267, 232823), (274, 389903), (278, 555167), (289, 254963), (291, 182747),
   (298, 1164287), (301, 32987), (302, 1411247), (303, 1990103), (305, 551063), (309, 79103),
   (314, 1968467), (321, 8604083), (326, 296987), (327, 10463), (334, 517367), (339, 1449563),
   (341, 2), (346, 1196123), (358, 9818867), (361, 58727), (362, 1050887), (365, 278687),
   (381, 1496567), (382, 383), (386, 14759483), (393, 5492567), (394, 2903387), (398, 1957763),
   (411, 3948887), (417, 418667), (422, 2827823), (427, 327983), (445, 810023), (446, 3175967),
   (447, 1628867), (451, 93503), (453, 10009487), (454, 11923403), (458, 1194923),
   (466, 3970787), (469, 473987), (471, 2264567), (478, 10047083), (481, 108803), (482, 2252387),
   (485, 968567), (489, 10225967), (501, 11214383), (502, 1738427), (505, 5853647),
   (511, 1718867), (514, 10649567), (519, 1150103), (526, 256163), (529, 1022387),
   (537, 10563863), (538, 37093487), (542, 6109967), (543, 12808283), (545, 8026727),
   (553, 773987), (554, 5101787), (561, 10103)]

theorem M_fst : M.map Prod.fst = List.range 562 := by decide +kernel

theorem M_ok : M.all mchk = true := by decide +kernel

theorem w_ok : W.all wchk = true := by decide +kernel

theorem cover2 : A108574.all (fun v => W.any (fun x => x.1 == v)) = true := by decide +kernel

theorem c561 : (List.range 561).all (fun r => r ^ 561 % 561 == r) = true := by decide +kernel

theorem primes_ok : ∀ x ∈ W, Nat.Prime x.2 := by
  simp only [W, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  norm_num

theorem primesL_ok : ∀ p ∈ primesL, Nat.Prime p := by
  simp only [primesL, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  norm_num

theorem compB_of {c : ℕ} (h1 : 1 < c) (h2 : ¬ c.Prime) : compB c = true := by
  unfold compB
  rw [List.any_eq_true]
  have hlt := (Nat.not_prime_iff_minFac_lt (by omega)).1 h2
  have hp := Nat.minFac_prime (show c ≠ 1 by omega)
  refine ⟨c.minFac, List.mem_range.2 hlt, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨hp.two_le, Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd c)⟩

theorem of_compB {c : ℕ} (h : compB c = true) : 1 < c ∧ ¬ c.Prime := by
  unfold compB at h
  rw [List.any_eq_true] at h
  obtain ⟨t, ht, h'⟩ := h
  rw [List.mem_range] at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
  refine ⟨by omega, fun hp => ?_⟩
  have := hp.eq_one_or_self_of_dvd t (Nat.dvd_of_mod_eq_zero h'.2)
  omega

theorem modeq_iff (d k : ℕ) : d ^ k ≡ d [MOD k] ↔ (d % k) ^ k % k = d % k := by
  unfold Nat.ModEq
  rw [Nat.pow_mod]

theorem checkB_spec {k j m : ℕ} (h : checkB (k, j, m) = true) :
    j < k ∧ 1 < j ∧ ¬ j.Prime ∧ ∀ d, d ^ k ≡ d [MOD k] → d ^ j ≡ d [MOD j] := by
  simp only [checkB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hjk, hm⟩, hc⟩, hdiv⟩, hall⟩ := h
  obtain ⟨h1, h2⟩ := of_compB hc
  refine ⟨hjk, h1, h2, fun d hd => ?_⟩
  rw [List.all_eq_true] at hall
  have hk : k ∣ m * k := dvd_mul_left k m
  have hj : j ∣ m * k := Nat.dvd_of_mod_eq_zero hdiv
  have hl : 0 < m * k := Nat.mul_pos hm (by omega)
  have h4 := hall (d % (m * k)) (List.mem_range.2 (Nat.mod_lt _ hl))
  rw [Nat.mod_mod_of_dvd d hk, Nat.mod_mod_of_dvd d hj] at h4
  rw [modeq_iff] at hd ⊢
  simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne,
    beq_iff_eq] at h4
  tauto

theorem per_mod {j A P : ℕ} (hj : 0 < j) (h : ∀ s < j, s ^ (A + P) % j = s ^ A % j)
    (s r q : ℕ) : s ^ (A + r + P * q) % j = s ^ (A + r) % j := by
  have h' : ∀ t, t ^ (A + P) % j = t ^ A % j := fun t => by
    rw [Nat.pow_mod, h _ (Nat.mod_lt _ hj), ← Nat.pow_mod]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show A + r + P * (q + 1) = (A + P) + (r + P * q) by ring, pow_add, Nat.mul_mod, h',
      ← Nat.mul_mod, ← pow_add, show A + (r + P * q) = A + r + P * q by ring, ih]

theorem dchk_spec {k j A P : ℕ} (h : dchk k j A P = true) :
    j < k ∧ 1 < j ∧ ¬ j.Prime ∧ ∀ d, d ^ k ≡ d [MOD k] → d ^ j ≡ d [MOD j] := by
  simp only [dchk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hjk, hc⟩, hkj⟩, hP⟩, hA⟩, hper⟩, hall⟩ := h
  obtain ⟨h1, h2⟩ := of_compB hc
  refine ⟨hjk, h1, h2, fun d hd => ?_⟩
  have hj0 : 0 < j := by omega
  have hdj : d ^ k ≡ d [MOD j] := Nat.ModEq.of_dvd (Nat.dvd_of_mod_eq_zero hkj) hd
  have hper' : ∀ s < j, s ^ (A + P) % j = s ^ A % j := fun s hs => by
    have := (List.all_eq_true.1 hper) s (List.mem_range.2 hs)
    simpa using this
  have hdec := Nat.mod_add_div (k - A) P
  have hk : k = A + (k - A) % P + P * ((k - A) / P) := by omega
  set s := d % j with hs
  have hslt : s < j := Nat.mod_lt _ hj0
  have h3 : s ^ k % j = s := by
    unfold Nat.ModEq at hdj
    rw [Nat.pow_mod] at hdj
    rw [hdj]
  rw [hk, per_mod hj0 hper'] at h3
  have h4 := (List.all_eq_true.1 hall) s (List.mem_range.2 hslt)
  simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne,
    beq_iff_eq] at h4
  have h5 : s ^ j % j = s := by tauto
  unfold Nat.ModEq
  rw [Nat.pow_mod, ← hs, h5]

/-- A composite `c < 562` has an entry of tag at least 2, which is either a term of A108574 or a
valid reduction entry. -/
theorem entry {c : ℕ} (h1 : 1 < c) (h2 : ¬ c.Prime) (e : ℕ × ℕ × ℕ × ℕ × ℕ) (he : e ∈ M)
    (hc : e.1 = c) : 2 ≤ e.2.1 ∧ (e.2.1 = 2 → c ∈ A108574) ∧
      (e.2.1 ≠ 2 → e.2.1 < c ∧ 1 < e.2.1 ∧ ¬ e.2.1.Prime ∧
        ∀ d, d ^ c ≡ d [MOD c] → d ^ e.2.1 ≡ d [MOD e.2.1]) := by
  have h := (List.all_eq_true.1 M_ok) e he
  obtain ⟨c', j, m, A, P⟩ := e
  simp only at hc
  subst hc
  dsimp only
  simp only [mchk] at h
  split_ifs at h with h0 h1' h2' h3'
  · simp only [decide_eq_true_eq] at h
    omega
  · exact absurd (primesL_ok _ (List.contains_iff_mem.1 h)) h2
  · exact ⟨by omega, fun _ => List.contains_iff_mem.1 h, fun h3 => absurd h2' h3⟩
  · exact ⟨by omega, fun h3 => absurd h3 h2', fun _ => dchk_spec h⟩
  · exact ⟨by omega, fun h3 => absurd h3 h2', fun _ => checkB_spec h⟩

theorem exists_entry {c : ℕ} (hc : c < 562) : ∃ e ∈ M, e.1 = c := by
  have : c ∈ M.map Prod.fst := by
    rw [M_fst]
    exact List.mem_range.2 hc
  simpa using this

theorem good_561 (n : ℕ) : Good n 561 := by
  refine ⟨by norm_num, by norm_num, fun d _ => ?_⟩
  rw [modeq_iff]
  have h := (List.all_eq_true.1 c561) (d % 561) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  simpa using h

theorem a_spec (n : ℕ) : Good n (a n) ∧ a n ≤ 561 :=
  ⟨Nat.sInf_mem (s := {k | Good n k}) ⟨561, good_561 n⟩, Nat.sInf_le (good_561 n)⟩

theorem sub (n : ℕ) : a n ∈ A108574 := by
  obtain ⟨hg, hle⟩ := a_spec n
  obtain ⟨e, he, hec⟩ := exists_entry (c := a n) (by omega)
  obtain ⟨ht, h2, h3⟩ := entry hg.1 hg.2.1 e he hec
  by_cases hte : e.2.1 = 2
  · exact h2 hte
  · exfalso
    obtain ⟨hjk, h1, h2', himp⟩ := h3 hte
    have hgj : Good n e.2.1 := ⟨h1, h2', fun d hd => himp d (hg.2.2 d hd)⟩
    have := Nat.sInf_le (s := {k | Good n k}) hgj
    unfold a at hjk
    omega

theorem a_prime (p v : ℕ) (hp : p.Prime) (h : wchk (v, p) = true) : a p = v := by
  simp only [wchk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hv562, hcv⟩, hpv⟩, hall⟩ := h
  obtain ⟨hv1, hv2⟩ := of_compB hcv
  have hgv : Good p v := by
    refine ⟨hv1, hv2, fun d hd => ?_⟩
    rw [hp.divisors, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · simp [Nat.ModEq]
    · exact (modeq_iff _ _).2 hpv
  apply le_antisymm (Nat.sInf_le hgv)
  refine not_lt.1 fun hlt => ?_
  have hg := Nat.sInf_mem (s := {k | Good p k}) ⟨v, hgv⟩
  set c := sInf {k | Good p k} with hcdef
  have hmem : c ∈ (M.take v).map Prod.fst := by
    rw [List.map_take, M_fst, List.take_range]
    exact List.mem_range.2 (by omega)
  obtain ⟨e, he, hec⟩ := List.mem_map.1 hmem
  have h5 := (List.all_eq_true.1 hall) e he
  obtain ⟨ht, -, -⟩ := entry hg.1 hg.2.1 e (List.mem_of_mem_take he) hec
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, hec] at h5
  rcases h5 with h5 | h5
  · omega
  · exact h5 ((modeq_iff _ _).1 (hg.2.2 p (Nat.mem_divisors_self p hp.ne_zero)))

end OMA.P_oeis_a295997

theorem OMA.solution : type_of% @OMA.S_oeis_a295997.main := by
  ext m
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, -, rfl⟩
    exact OMA.P_oeis_a295997.sub n
  · intro hm
    have h := (List.all_eq_true.1 OMA.P_oeis_a295997.cover2) m hm
    simp only [List.any_eq_true, beq_iff_eq] at h
    obtain ⟨⟨v, p⟩, hx, hv⟩ := h
    simp only at hv
    subst hv
    have hpr := OMA.P_oeis_a295997.primes_ok _ hx
    exact ⟨p, hpr.one_lt.le, OMA.P_oeis_a295997.a_prime p v hpr
      ((List.all_eq_true.1 OMA.P_oeis_a295997.w_ok) _ hx)⟩
