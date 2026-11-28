import PEqualNP.Outside.L_meta_9338

namespace Checkpoint142.QuadSymmetry
open Finset PEqualNP.Outside.L_meta_9338


def tripleMarks (i : Fin 20) := (#[[0, 1, 2],[0, 1, 3],[0, 2, 3],[0, 1, 4],[0, 2, 4],[1, 2, 4],[1, 2, 5],[2, 5, 6],[2, 5, 8],[0, 7, 8],[2, 6, 9],[2, 11, 14],[7, 11, 14],[0, 13, 14],[1, 13, 14],[6, 13, 14],[4, 11, 16],[2, 23, 24],[13, 14, 27],[35, 39, 57]]: Array (List H))[i.val]!

def quadMarks (i : Fin 235) := (#[[0, 1, 2, 3],[0, 1, 2, 4],[0, 1, 3, 4],[0, 2, 3, 4],[1, 2, 3, 4],[0, 1, 2, 5],[0, 1, 3, 5],[1, 2, 3, 5],[0, 1, 4, 5],[1, 2, 4, 5],[2, 3, 4, 5],[0, 1, 2, 6],[0, 1, 3, 6],[0, 1, 5, 6],[0, 2, 5, 6],[1, 2, 5, 6],[2, 3, 5, 6],[2, 4, 5, 6],[0, 2, 4, 8],[1, 2, 4, 8],[0, 3, 4, 8],[0, 2, 5, 8],[1, 2, 5, 8],[1, 3, 5, 8],[2, 3, 5, 8],[3, 4, 5, 8],[2, 5, 6, 8],[3, 5, 6, 8],[0, 1, 7, 8],[0, 2, 7, 8],[0, 3, 7, 8],[0, 5, 7, 8],[1, 5, 7, 8],[0, 6, 7, 8],[1, 2, 5, 9],[0, 2, 6, 9],[1, 2, 6, 9],[2, 4, 6, 9],[2, 5, 6, 9],[2, 5, 8, 9],[3, 7, 8, 9],[1, 2, 5, 10],[1, 3, 5, 10],[1, 4, 5, 10],[0, 1, 7, 10],[1, 5, 7, 10],[2, 5, 8, 10],[1, 2, 5, 11],[2, 5, 6, 11],[5, 6, 7, 11],[5, 6, 9, 11],[0, 2, 6, 12],[2, 3, 6, 12],[2, 5, 11, 12],[0, 1, 8, 14],[1, 5, 8, 14],[2, 5, 8, 14],[5, 6, 8, 14],[5, 7, 8, 14],[0, 2, 9, 14],[0, 4, 9, 14],[2, 5, 9, 14],[2, 6, 9, 14],[0, 7, 9, 14],[4, 7, 9, 14],[6, 7, 9, 14],[0, 2, 11, 14],[1, 2, 11, 14],[2, 4, 11, 14],[1, 5, 11, 14],[2, 5, 11, 14],[2, 6, 11, 14],[0, 7, 11, 14],[1, 7, 11, 14],[2, 7, 11, 14],[3, 7, 11, 14],[4, 7, 11, 14],[5, 7, 11, 14],[6, 7, 11, 14],[2, 9, 11, 14],[7, 9, 11, 14],[0, 1, 12, 14],[0, 9, 12, 14],[7, 9, 12, 14],[0, 1, 13, 14],[0, 2, 13, 14],[1, 2, 13, 14],[0, 3, 13, 14],[1, 3, 13, 14],[1, 4, 13, 14],[2, 4, 13, 14],[3, 4, 13, 14],[1, 5, 13, 14],[0, 6, 13, 14],[1, 6, 13, 14],[2, 6, 13, 14],[3, 6, 13, 14],[4, 6, 13, 14],[0, 7, 13, 14],[3, 7, 13, 14],[0, 8, 13, 14],[4, 8, 13, 14],[5, 8, 13, 14],[0, 9, 13, 14],[3, 9, 13, 14],[7, 9, 13, 14],[6, 10, 13, 14],[2, 11, 13, 14],[7, 11, 13, 14],[0, 12, 13, 14],[4, 12, 13, 14],[2, 5, 10, 15],[5, 7, 10, 15],[5, 6, 11, 15],[6, 7, 11, 15],[0, 3, 12, 15],[3, 5, 12, 15],[0, 6, 12, 15],[4, 11, 13, 15],[3, 12, 13, 15],[7, 9, 14, 15],[9, 13, 14, 15],[0, 4, 11, 16],[2, 4, 11, 16],[3, 4, 11, 16],[4, 5, 11, 16],[2, 6, 11, 16],[4, 6, 11, 16],[4, 7, 11, 16],[4, 8, 11, 16],[3, 4, 12, 16],[3, 10, 12, 16],[8, 9, 15, 16],[3, 12, 15, 16],[5, 9, 10, 18],[9, 10, 15, 19],[3, 10, 15, 20],[2, 5, 9, 24],[5, 9, 10, 24],[5, 8, 14, 24],[5, 9, 14, 24],[7, 11, 14, 24],[5, 12, 14, 24],[4, 9, 15, 24],[2, 12, 15, 24],[3, 12, 15, 24],[4, 12, 15, 24],[6, 12, 15, 24],[10, 12, 15, 24],[12, 14, 15, 24],[4, 8, 16, 24],[2, 12, 16, 24],[3, 12, 16, 24],[4, 12, 16, 24],[12, 14, 16, 24],[5, 8, 17, 24],[5, 10, 17, 24],[4, 13, 17, 24],[5, 6, 20, 24],[4, 15, 20, 24],[7, 15, 20, 24],[2, 4, 21, 24],[3, 4, 21, 24],[2, 5, 21, 24],[4, 6, 21, 24],[4, 13, 21, 24],[7, 14, 21, 24],[4, 16, 21, 24],[4, 17, 21, 24],[2, 18, 21, 24],[4, 19, 21, 24],[4, 17, 22, 24],[0, 2, 23, 24],[1, 2, 23, 24],[2, 3, 23, 24],[2, 4, 23, 24],[2, 6, 23, 24],[2, 7, 23, 24],[2, 9, 23, 24],[2, 11, 23, 24],[2, 14, 23, 24],[7, 14, 23, 24],[2, 18, 23, 24],[4, 21, 23, 24],[14, 21, 23, 24],[5, 8, 20, 25],[13, 14, 17, 26],[10, 17, 19, 26],[6, 17, 22, 26],[0, 13, 14, 27],[1, 13, 14, 27],[3, 13, 14, 27],[7, 13, 14, 27],[13, 14, 21, 27],[1, 14, 21, 35],[4, 16, 24, 37],[10, 17, 24, 37],[7, 20, 24, 37],[2, 21, 24, 37],[2, 23, 24, 37],[7, 20, 25, 37],[0, 18, 26, 37],[7, 20, 26, 37],[10, 20, 26, 37],[13, 20, 26, 37],[10, 18, 27, 37],[6, 21, 27, 37],[10, 16, 28, 37],[7, 20, 28, 37],[1, 21, 28, 37],[7, 21, 28, 37],[16, 21, 28, 37],[21, 27, 28, 37],[4, 17, 29, 37],[6, 7, 32, 37],[7, 9, 32, 37],[18, 29, 32, 37],[7, 20, 33, 37],[0, 7, 36, 37],[21, 28, 37, 57],[18, 29, 37, 57],[28, 35, 37, 57],[0, 36, 37, 57],[4, 36, 37, 57],[23, 24, 38, 57],[23, 24, 39, 57],[0, 35, 39, 57],[1, 35, 39, 57],[2, 35, 39, 57],[3, 35, 39, 57],[31, 36, 39, 57],[23, 28, 40, 57],[18, 29, 40, 57],[31, 49, 57, 84],[25, 49, 65, 84]]: Array (List H))[i.val]!

abbrev Sym := Fin 10
private def reflect (b : Box) : Box :=
  (b.2.image (fun x => -x),b.1.image (fun x => -x))

private def flipped : Array H := #[120,84,14,57,8,111,140,78,4,77,142,161,51,167,2,88,118,50,100,115,32,79,116,119,121,141,60,82,138,154,69,155,20,52,81,80,83,85,40,99,38,104,96,55,48,97,109,94,44,110,17,12,33,54,53,43,56,3,130,147,26,68,124,133,72,65,70,139,61,30,66,76,64,136,151,153,71,9,7,21,35,34,27,36,1,37,91,163,15,160,144,86,159,164,47,105,42,45,98,39,18,145,143,146,41,95,106,108,107,46,49,5,123,131,128,19,22,132,16,23,0,24,156,112,62,166,126,165,114,162,58,113,117,63,148,137,73,135,28,67,6,25,10,102,90,101,103,59,134,150,149,74,152,75,29,31,122,158,157,92,89,11,129,87,93,127,125,13]
private def inverses : Array (Array H) := #[#[15,137,93,98,144,146,50,164,91,161,5,18,163,53,22,11,135,89,145,56,95,86,23,143,14,0,139,162,55,51,97,4,10,134,90,142,109,20,133,138,88,141,54,110,85,12,136,17,2,52,21,8,96,140,84,3,7,127,25,32,158,103,37,47,159,128,106,41,131,122,45,107,126,24,48,35,31,120,30,44,99,34,130,40,160,157,129,28,108,49,42,132,33,39,101,125,105,123,46,156,102,29,26,38,100,36,121,43,27,124,104,92,19,16,1,87,13,6,94,9,113,166,63,152,119,83,57,69,155,82,116,67,153,114,70,62,167,68,112,65,111,115,66,154,64,71,60,165,74,79,72,117,77,149,118,147,76,73,81,148,75,150,78,151,80,58,59,61],#[26,108,9,30,132,139,163,130,92,47,84,100,159,140,91,102,55,99,160,144,1,24,8,138,105,109,22,34,123,134,45,52,46,95,40,145,122,119,68,76,118,167,150,147,77,80,115,78,82,166,65,75,61,153,117,112,60,97,38,50,94,44,156,161,32,20,126,121,14,33,137,120,56,101,142,2,10,81,113,155,58,57,116,148,19,35,36,110,128,124,136,98,42,162,41,96,158,18,129,107,13,7,89,143,74,66,83,154,62,71,149,103,88,4,28,6,12,43,79,67,106,16,104,21,127,133,39,51,146,157,37,54,15,31,3,27,131,86,87,11,59,72,64,151,114,111,73,48,85,141,0,25,135,17,165,69,5,29,164,49,93,23,125,70,152,53,90,63],#[84,50,118,77,52,109,2,117,47,32,115,68,34,116,140,163,161,147,134,142,130,159,167,153,0,85,51,72,3,86,48,69,141,133,165,135,131,38,100,26,58,101,105,61,94,81,76,156,121,123,104,39,59,27,16,157,151,110,88,4,74,79,89,7,35,83,107,71,162,136,143,149,53,5,90,70,164,28,42,43,19,124,29,125,24,99,82,57,40,112,60,55,14,95,120,166,122,138,145,25,37,111,15,17,1,78,33,148,160,73,87,41,62,96,18,158,154,63,6,49,44,30,113,119,45,65,20,97,56,22,126,155,139,106,114,64,31,21,127,146,92,9,80,75,108,150,132,103,66,67,98,128,23,152,13,36,8,91,10,137,144,54,11,102,46,12,93,129],#[37,75,50,25,30,54,61,44,74,13,79,63,66,43,72,82,46,57,64,27,5,41,53,12,59,78,31,10,3,40,29,6,26,65,38,9,7,73,45,11,58,80,52,2,42,28,67,39,1,60,51,24,0,8,62,77,4,119,105,87,113,101,118,111,93,103,110,88,106,91,99,85,102,112,104,90,109,92,117,100,89,86,114,84,127,144,137,148,133,141,120,152,125,154,123,155,147,128,136,150,134,142,149,124,122,135,129,121,143,126,140,166,165,164,158,163,161,156,157,162,76,22,81,56,34,17,19,49,36,71,16,33,23,55,48,14,21,70,68,35,47,15,32,20,83,69,18,108,116,94,107,95,96,97,115,98,131,145,151,132,153,139,130,146,138,160,167,159],#[10,115,101,102,95,97,60,33,166,138,148,150,153,121,112,113,20,75,68,84,134,137,156,132,62,67,96,36,7,12,162,129,89,71,28,18,136,114,17,21,73,69,85,27,135,157,151,0,11,64,90,93,29,23,152,63,125,116,2,8,76,100,57,65,139,160,161,123,14,22,91,26,98,66,4,124,88,15,111,86,133,3,70,5,55,56,108,80,109,38,46,167,140,155,52,81,82,145,163,83,110,43,154,143,54,104,146,39,141,49,53,119,78,142,144,50,105,42,51,164,117,34,58,94,99,9,122,126,159,147,24,92,130,103,6,13,35,149,74,158,25,31,87,16,165,59,127,32,61,1,120,30,128,19,72,131,40,44,77,47,118,107,41,48,106,45,79,37],#[51,57,119,114,72,77,25,106,111,85,54,8,99,44,73,78,38,102,1,58,100,104,80,9,15,55,69,97,32,48,115,21,76,33,108,16,94,62,53,4,93,41,79,103,110,66,12,42,29,6,83,70,98,35,96,49,36,82,50,0,91,113,37,24,84,64,118,30,39,26,59,92,68,14,47,20,81,5,63,74,88,28,18,19,86,109,65,10,117,45,31,60,2,40,101,46,87,27,61,95,116,56,17,34,90,67,7,13,43,23,107,112,11,52,3,105,75,22,89,71,166,161,144,155,165,126,133,140,147,120,157,150,121,167,146,139,159,138,160,151,164,162,152,128,154,129,124,163,137,127,141,156,130,132,158,136,135,142,122,123,148,153,131,143,149,134,145,125],#[103,38,113,74,44,110,9,118,58,77,92,28,80,84,13,101,109,75,43,7,67,117,89,52,6,102,41,82,12,99,62,24,10,46,112,40,60,29,106,53,59,104,85,64,114,0,39,90,31,27,93,25,63,54,73,87,11,108,97,35,81,68,94,36,83,47,115,20,107,56,34,71,55,33,96,18,95,48,16,21,69,23,49,17,79,119,50,26,66,88,30,42,4,100,65,105,61,45,2,78,57,91,1,8,72,5,51,3,86,37,111,76,19,98,32,116,22,14,70,15,150,155,156,163,147,136,126,162,140,121,149,134,143,166,158,137,154,129,148,122,165,152,127,141,157,125,135,167,132,130,159,153,138,145,151,146,128,161,124,142,123,144,120,164,133,139,160,131],#[110,10,140,162,55,96,56,138,134,137,52,89,145,20,109,7,12,143,95,97,163,136,84,18,101,43,102,129,108,36,156,28,38,46,121,33,132,90,54,93,135,17,21,146,141,0,11,85,53,23,104,29,157,49,125,27,39,40,44,103,122,126,34,107,158,24,130,47,99,41,35,159,6,13,94,92,9,25,31,48,127,106,87,16,166,154,62,67,167,115,83,112,113,71,155,60,153,82,68,148,150,80,75,81,152,114,63,69,64,73,151,149,117,118,74,147,77,58,165,59,142,144,2,8,139,98,50,88,14,22,161,4,91,124,100,42,160,105,123,26,133,164,51,15,3,86,5,120,45,32,30,128,19,1,131,37,119,66,116,57,65,78,76,111,70,79,61,72],#[7,106,143,140,41,40,93,122,163,127,89,84,158,11,110,109,31,162,99,54,136,134,52,24,85,90,44,126,12,10,141,0,53,103,135,25,137,104,13,9,157,87,46,129,125,39,92,27,29,102,43,38,121,6,156,101,28,107,23,21,159,146,95,96,130,47,145,18,34,35,55,138,48,97,17,20,56,16,108,49,132,36,94,33,147,149,77,114,154,60,62,118,64,112,152,117,166,74,82,165,155,67,113,63,150,80,59,73,75,58,148,167,115,71,68,153,83,69,151,81,164,128,86,45,144,8,5,3,37,91,133,51,30,142,2,4,120,88,161,50,123,124,42,1,105,100,26,131,98,15,22,139,14,32,160,19,66,65,111,72,119,79,57,61,78,70,116,76],#[120,84,14,57,8,111,140,78,4,77,142,161,51,167,2,88,118,50,100,115,32,79,116,119,121,141,60,82,138,154,69,155,20,52,81,80,83,85,40,99,38,104,96,55,48,97,109,94,44,110,17,12,33,54,53,43,56,3,130,147,26,68,124,133,72,65,70,139,61,30,66,76,64,136,151,153,71,9,7,21,35,34,27,36,1,37,91,163,15,160,144,86,159,164,47,105,42,45,98,39,18,145,143,146,41,95,106,108,107,46,49,5,123,131,128,19,22,132,16,23,0,24,156,112,62,166,126,165,114,162,58,113,117,63,148,137,73,135,28,67,6,25,10,102,90,101,103,59,134,150,149,74,152,75,29,31,122,158,157,92,89,11,129,87,93,127,125,13]]
private def pairEnds : Array (H × H) := #[(0,1),(0,2),(1,2),(13,14)]
private def pairMoves : Array (Fin 4 × List Sym) := #[(0,[]),(0,[]),(1,[]),(1,[4,8,1,3]),(1,[8,7,5,0]),(1,[0,6,2,1]),(2,[9,1,8,6]),(2,[6,5,5,2]),(2,[3,5,6]),(0,[2,6,3,1]),(1,[3,8,1,1]),(1,[8,3,1]),(0,[1,8,7,2]),(0,[6,0,1,2,0]),(1,[2,5,8,6]),(1,[5,7,1,3]),(2,[4,8,1,3]),(2,[9,6,1,0]),(2,[5,8,6,6]),(0,[0,2,7,0,0]),(1,[1,0,0,1]),(1,[3,5,4,0]),(2,[8,9,4,0]),(0,[6,2,3,6]),(1,[1,4,0,0]),(1,[4,3,7]),(2,[7,9,1,5]),(0,[0,6,5]),(1,[2,3,4,2]),(1,[4,2,5,0,0]),(0,[9,5,0,1,0]),(2,[5,5,2,3]),(2,[1,8,7,3]),(0,[4,6,1,2]),(0,[5,2,7,4]),(0,[1,8,2,2]),(3,[0,4,2]),(2,[0,7,6,1]),(1,[3,5,6]),(1,[6,3,0,6]),(0,[5,9,8,9]),(0,[4,8,5,1,0]),(2,[0,5,2,2]),(0,[6,2,4,3]),(2,[2,3,4,2]),(0,[8,7,5,0]),(3,[0,5,8,0]),(1,[3,1,3,1]),(1,[5,7,5]),(0,[2,3,5]),(1,[5,0,7,2]),(1,[8,9,4,0]),(2,[1,9,4,0]),(2,[6,0,6,2]),(0,[1,9,4,0]),(2,[3,7,7]),(0,[9,5,6,0]),(2,[4,1,1]),(1,[1,7,6,0]),(1,[8,8,9,2]),(0,[7,5,7,0,0]),(3,[3,8,0]),(1,[2,3,3,3]),(1,[0,7,9,1]),(2,[4,8,1,2]),(0,[6,5,1,1,0]),(0,[9,7,8,9]),(2,[6,6,1,5]),(1,[3,0,2,5]),(1,[7,0,5,5]),(2,[7,3,6]),(0,[4,2,6,6]),(0,[6,7,4,4]),(2,[6,4,7,2]),(2,[0,4,7]),(0,[2,7,5,1,0]),(0,[7,3,8,2,1]),(2,[0,5,9,7]),(0,[0,6,3,2]),(0,[5,3,2,9]),(0,[6,7,6,5,0]),(2,[6,2,4,3]),(0,[8,8,6,5,0]),(0,[7,8,6,2,1]),(1,[9,6,1,0]),(1,[3,8,0,9]),(2,[5,1,7]),(0,[6,3,0,6]),(2,[9,6,3,5]),(1,[3,7,4]),(1,[9,2,0,2]),(0,[1,4,0,0]),(2,[2,2,9]),(2,[5,7,5]),(0,[2,2,9]),(0,[3,7,7]),(0,[8,7,9,8]),(2,[0,6,4,2]),(0,[7,5,2,1,1]),(3,[5,1,2]),(0,[1,6,5,6,0]),(2,[2,1,0,2]),(0,[8,5,4,2]),(0,[9,7,8,2]),(2,[3,6,9,5]),(0,[2,0,3,3]),(0,[0,3,9,5]),(3,[4,3,2]),(0,[3,7,4]),(0,[2,4,1,8]),(0,[8,5,3,3]),(0,[3,4,8,3,0]),(2,[1,8,2,3]),(1,[5,3,2,2]),(1,[6,0,6,2]),(2,[4,7,8,4]),(0,[5,0,7,2]),(0,[2,5,3,0,0]),(0,[2,2,1,4]),(3,[2,9,4]),(0,[5,0,5,9]),(2,[2,7,1,2]),(2,[2,1,2,0]),(0,[2,3,3,2]),(0,[7,0,2,3]),(2,[1,0,0,1]),(1,[6,5,1,1,0]),(1,[5,1,7]),(3,[4,3,1]),(0,[0,5,1,4]),(2,[3,2,1,6]),(0,[1,8,8,3]),(0,[3,3,7,9,0]),(2,[6,3,6]),(1,[0,6,3,3]),(1,[6,7,4,4]),(0,[5,1,3,7]),(2,[5,6,5,0]),(0,[2,7,1,2]),(0,[7,3,6]),(1,[0,4,7]),(1,[7,0,6,2]),(2,[4,6,1,3]),(0,[2,1,2,0]),(0,[5,8,8]),(0,[4,2,0,5]),(2,[5,6,9,6]),(0,[6,3,6]),(0,[7,3,2,3]),(0,[6,0,3,0]),(2,[2,3,3,2]),(0,[1,7,2,6]),(0,[2,3,2,1]),(3,[1,4,8]),(3,[2,2,6]),(0,[1,6,9]),(1,[4,1,1]),(1,[9,0,9,1]),(0,[9,7,7,4]),(0,[9,4,9,4,0]),(3,[5,1,0,0]),(0,[7,0,3,0]),(2,[9,0,6,1]),(2,[7,6,1,5]),(0,[5,7,1,3]),(2,[7,0,3,0]),(0,[6,0,2,3]),(0,[0,8,0,3])]
private def tripleMoves : Array (Array (Fin 20 × List Sym)) := #[#[(0,[]),(0,[]),(0,[]),(1,[]),(3,[]),(0,[8,2,7,9,6,2]),(0,[2,9,6,0,1,0]),(7,[6,3,4,4,2,1]),(0,[0,8,7,3,0]),(1,[0,8,7,3,0]),(1,[8,3,1]),(0,[8,3,1]),(7,[0,0,4,7,4]),(7,[9,7,1,8,0]),(0,[5,6,7,5,9,2]),(3,[7,6,5,0,1]),(0,[0,2,5,9,3,2]),(7,[0,6,1,8,1]),(8,[3,6,3,2,0]),(10,[0,6,1,8,1]),(10,[9,6,1,6,0]),(13,[3,4,1,9,1]),(7,[3,2,6,5,7,0]),(16,[2,7,8,2,1]),(3,[8,3,1]),(0,[7,4,9,3,2]),(0,[7,9,1,5]),(7,[9,6,1,6,0]),(8,[2,1,4,3,2]),(10,[7,3,8,3,0]),(7,[7,3,8,3,0]),(7,[2,8,6,1,5]),(8,[6,0,4,7,4]),(10,[0,0,0,7,2]),(16,[3,5,3,7,4]),(12,[0,5,2,6]),(17,[3,7,7,7,2]),(0,[9,3,1,6,0,6]),(0,[0,7,1,2,9]),(3,[7,9,1,5]),(7,[1,3,9,0,6,0]),(10,[2,6,4,6,8]),(8,[0,0,9,4,2,0]),(16,[2,6,8]),(7,[9,8,5,8,6,0]),(10,[2,8,9,5]),(13,[4,7,6,7]),(8,[6,8,3,1,5,0]),(10,[3,8,6,2,3]),(12,[8,2,0,2,0]),(10,[7,3,6,2,2,0]),(8,[1,0,1,4,2,0]),(12,[2,9,7,8,2]),(12,[2,4,4,0,1]),(16,[5,4,4,0,3]),(12,[3,0,4,7]),(17,[7,7,6,4,1]),(0,[1,7,2,9,7,5]),(3,[5,5,3,0]),(0,[3,9,4,1,6,0]),(10,[7,4,6,2,9]),(13,[3,2,7,6,9]),(8,[5,4,3,2,2,0]),(10,[9,2,9,6,1,0]),(7,[5,9,6,0,2]),(7,[2,5,9,7,7,2]),(16,[9,2,7,3,5]),(12,[2,5,5,7,9]),(10,[4,8,2,4,7]),(8,[0,9,7,7,6]),(12,[0,7,3,4,8]),(17,[2,1,8,1,7]),(10,[5,1,5,8,1]),(8,[9,4,7,9,3,0]),(12,[9,2,3,9,4]),(16,[9,5,6,6,0]),(12,[0,0,7,2]),(8,[9,3,7,6,2]),(10,[1,7,3,1,2]),(12,[5,3,5,7,5]),(12,[5,6,5,9,0]),(12,[2,0,8,6,2]),(12,[7,8,7,7]),(19,[9,6,3,3]),(0,[5,8,5,7,0]),(1,[5,8,5,7,0]),(0,[7,6,5,0,1]),(1,[5,8,3,0,0]),(7,[6,5,7,3,0,0]),(10,[1,3,7,9,3]),(13,[4,7,6,0,3]),(1,[4,8,1,4,4]),(0,[4,8,1,4,4]),(7,[9,7,7,8,8,0]),(7,[1,3,7,9,3]),(7,[4,1,6]),(16,[1,4]),(7,[2,5,1,8,9]),(12,[9,4,0,7,1]),(13,[5,5,2,5,2]),(10,[6,5,9,8,3,0]),(7,[0,6,3,0,9,7]),(7,[6,2,6,0,4]),(16,[4,0,4,7]),(7,[7,2,2,1,6,1]),(7,[5,7,5,2]),(7,[6,8,7,4,6]),(17,[2,9,4,3,5]),(16,[4,9,0,9]),(16,[8,3,6,6,1]),(17,[2,7,1,3]),(7,[9,4,7,4,3]),(7,[1,9,2,1,2]),(13,[6,5,1,1,0]),(10,[7,9,2,8]),(12,[9,4,2,0,0]),(16,[6,5,1,0,1]),(12,[3,6,8,9,1]),(16,[5,4,3,2,1]),(17,[3,8,3,9]),(1,[6,4,5,4,3]),(0,[6,4,5,4,3]),(0,[5,5,3,0]),(1,[5,5,3,0]),(7,[8,8,4,8,2]),(7,[2,9,4,1,6,0]),(0,[0,8,7,5,5]),(1,[6,2,1,1,4]),(13,[3,5,7,2,1]),(10,[9,2,0,7,6]),(7,[2,6,6,6,9,1]),(7,[6,4,1,3,6,0]),(7,[1,9,1,5,1,3]),(7,[9,7,0,4,6,3]),(13,[0,6,5]),(10,[0,9,1,0,5,0]),(16,[4,7,3,3]),(7,[2,8,2,4,3]),(12,[4,0,5,9]),(16,[7,7,8,4,1]),(10,[1,5,6,9,3]),(13,[0,5,2,6,8]),(7,[2,4,9,2,8]),(12,[9,6,5,7,3]),(7,[9,7,0,8,4,3]),(16,[3,6,7,5,1]),(12,[2,3,9,8,6]),(7,[8,6,3,8,0,0]),(7,[4,8,2,4,7]),(16,[6,6,3,0,1]),(7,[4,4,7,1,2]),(16,[3,6,3,1]),(17,[1,7,6,0]),(17,[0,9,2,8,2]),(17,[0,1,0,1,6]),(16,[2,0,0,6,0]),(1,[0,3,5,5]),(0,[1,9,8,9,3]),(7,[1,3,1,9,0]),(10,[5,9,1,8,3]),(13,[6,9,5,2,0]),(7,[1,6,0,9,6]),(12,[9,0,7,2,1,1]),(7,[7,6,6,3,8]),(16,[5,3,8,1,2]),(7,[1,7,3,1,2]),(16,[1,1,6,0,9]),(17,[9,8,5,4,0])],#[(0,[]),(0,[]),(0,[]),(2,[]),(4,[]),(5,[7,9,0,2,5,1]),(0,[0,7,6,8,0,0]),(5,[7,9,3,8,4]),(5,[5,8,4,9,0]),(1,[1,1,1,3,2]),(4,[7,3,2,3]),(5,[9,1,2,5,8,0]),(8,[5,1,8,0,2,0]),(0,[4,7,6,0,3]),(5,[1,9,1,5,6]),(4,[0,5,7,5]),(0,[0,6,1,8,1]),(5,[9,3,5,7,3]),(8,[6,4,9,8,1]),(1,[8,2,0,0,0]),(4,[6,8,8,7]),(5,[8,6,9,6]),(5,[9,1,5,5]),(10,[5,8,4,6,1]),(3,[6,2,8,8,3]),(5,[1,1,7,4,6]),(0,[9,0,1,5,3,1]),(0,[0,9,6,1,6]),(5,[9,3,9,0]),(3,[6,3,1,6,9]),(0,[8,9,8,0,8,3]),(0,[3,9,4,1,4]),(5,[0,7,4,2,4]),(10,[2,9,4,3,6]),(3,[1,0,8,5,0]),(13,[5,6,3,2,3,0]),(13,[9,0,3,2,1]),(0,[3,5,8,9,8]),(5,[4,7,5,8,0]),(3,[0,5,7,5]),(0,[6,2,6,0,9,1]),(10,[9,6,2,0,7]),(5,[4,4,2,0,2]),(3,[8,6,4,3,4]),(5,[0,2,2,5,1]),(3,[3,4,6,1,1]),(13,[3,9,1,6,5,0]),(5,[4,1,4,0,4]),(3,[7,3,7,6,1,0]),(13,[7,9,2,3,2]),(4,[4,7,8,4]),(5,[3,0,3,9,4,0]),(5,[8,3,0,9,8]),(8,[3,4,0,1,5,0]),(10,[7,8,7,4,6]),(8,[8,8,3,3,1,0]),(8,[5,2,2,9]),(5,[1,3,3,2,3]),(2,[9,1,7,0]),(15,[4,6,1,0]),(3,[7,5,7,0,0]),(15,[3,8,0]),(5,[6,9,2,9,4,0]),(3,[9,3,9,0]),(0,[9,7,0,7,0,2]),(0,[5,7,6,9,3]),(3,[1,1,0,3,3]),(5,[3,4,6,1,1]),(3,[4,7,5,8,0]),(5,[0,8,6,2,2]),(0,[6,9,1,6,6,0]),(0,[9,2,5,7,6,3]),(1,[3,6,5,8,0]),(0,[2,2,3,5,3]),(0,[3,7,6,2,1]),(1,[5,7,7,7,1]),(0,[5,6,8,0,4]),(0,[5,5,7,4,5]),(1,[1,6,5,1,0]),(0,[2,0,7,8,0]),(0,[1,5,9,0,9]),(0,[6,8,8,7]),(13,[4,7,9,0,1]),(10,[1,4,9,0]),(5,[9,8,5,3,4]),(4,[9,8,1,9,0]),(5,[9,4,4,2,1,0]),(1,[7,6,0,1]),(5,[7,7,5,0,9]),(4,[3,0,5,7]),(5,[8,5,6,2,9]),(10,[4,6,0,3,0]),(0,[8,1,4,7,4]),(8,[6,2,7,7,7]),(0,[1,3,6,0,6,0]),(8,[6,2,9,2,7,0]),(10,[5,7,7,2,1]),(8,[4,5,4,0,0,0]),(8,[3,1,6,0,3]),(13,[0,2,0,5,0]),(3,[0,7,4,2,4]),(5,[1,0,8,5,0]),(13,[3,9,4,7,0]),(10,[8,9,4,0,2]),(0,[0,9,5,8,2,3]),(0,[6,2,5,9,6]),(13,[5,9,3,4,1]),(13,[2,4,9,8,7]),(10,[9,7,5,0,1,0]),(10,[8,5,8,1,0,1]),(8,[6,9,6,6]),(0,[2,3,9,4,6,3]),(0,[5,6,3,9,3,0]),(5,[7,6,3,0,1]),(3,[0,7,3,7]),(5,[4,7,8,4]),(3,[5,1,3,2,5]),(0,[0,9,5,6,9]),(1,[9,6,2,7,0]),(13,[1,4,5,7,1]),(3,[5,0,5,9]),(5,[7,1,5,1,5]),(5,[2,6,4,4,1]),(3,[1,4,1,0,1]),(0,[0,0,9,1,8]),(0,[2,2,7,0,9]),(5,[8,4,8,3]),(3,[3,0,5,7]),(13,[5,2,0,4,7]),(10,[0,2,9,0,8]),(0,[2,1,9,1,2]),(0,[9,0,3,4,2]),(13,[9,2,2,3,8]),(5,[1,9,1,2,5]),(5,[8,0,6,5,9]),(4,[0,1,8,2]),(10,[4,3,5,8]),(8,[7,1,4,8,2]),(8,[4,8,6,9,2]),(10,[6,6,5,8,1]),(4,[4,6,0,2,1]),(5,[3,9,8,3,0]),(5,[1,3,9,5,0,0]),(8,[9,6,0,8,2]),(8,[2,1,7,5,2]),(10,[2,1,3,1,4,0]),(8,[6,2,5,6,4,0]),(0,[5,2,1,3,1]),(0,[7,3,2,3]),(1,[0,9,8,1]),(0,[8,5,6,3,7]),(1,[1,4,4,0,6]),(13,[7,2,0,8,0]),(13,[5,7,4,5,1,0]),(13,[1,6,5,2,2,0]),(10,[6,3,5,8,9]),(3,[8,4,8,3]),(5,[0,7,3,7]),(13,[8,5,5,0,7]),(10,[8,6,9,5,3]),(13,[8,5,1,4,1,0]),(8,[8,8,6,1,2]),(8,[6,2,1,5,2]),(8,[0,0,2,5,0]),(10,[7,1,5,4,5]),(0,[0,1,8,2]),(10,[9,7,2,0,1]),(13,[0,7,1,8,1])],#[(0,[]),(0,[]),(0,[]),(0,[1,3,2,2,3]),(5,[]),(6,[]),(0,[1,4,9,2]),(0,[0,9,0,1,2]),(5,[1,3,2,2,3]),(0,[6,0,2,9,5,0]),(0,[9,6,6,4,0,0]),(6,[8,2,3,0]),(6,[2,6,2,9]),(6,[9,7,1,8,0]),(6,[2,3,4,4,1]),(5,[1,5,2,3,1]),(0,[8,9,8,2,5]),(0,[3,7,2,9,0,0]),(0,[2,3,4,4,1]),(0,[8,6,8,7,4]),(0,[1,6,6,5,3]),(14,[5,7,1,3,2]),(0,[1,5,2,3,1]),(7,[5,7,4,9,3]),(0,[5,2,6,5,3,1]),(6,[1,4,9,2]),(0,[6,9,0,9,5]),(6,[0,9,0,1,2]),(6,[5,4,7,3,0]),(7,[5,8,3,9,2]),(6,[2,9,2,9]),(7,[8,4,9,2,1]),(5,[2,3,2,7,2,0]),(0,[1,0,6,7,9]),(0,[0,6,5,5,9,1]),(14,[1,9,8,8,4]),(7,[2,9,5,2,2,4]),(0,[2,6,1,0,2]),(6,[4,0,9,8,1]),(0,[8,1,4,7,7]),(6,[6,2,1,9,7]),(0,[0,7,9,2,0]),(5,[5,6,0,2,1]),(0,[6,8,9,1,0,4]),(0,[0,9,5,3,1]),(5,[2,6,1,0,2]),(0,[9,8,7,5,2,0]),(6,[0,2,8,2,0]),(7,[7,0,9,8,2,0]),(14,[2,1,5,2,4]),(0,[5,6,0,2,1]),(11,[3,6,9,1]),(0,[8,4,8,2,8]),(7,[7,9,1,2,8,0]),(7,[0,2,4,4,9,2]),(7,[7,6,9,8,4]),(14,[1,3,1,5,3]),(5,[1,0,6,7,9]),(5,[4,0,9,8,1]),(14,[7,9,2,3,1]),(5,[0,9,0,1,2]),(5,[2,3,6,6,9,1]),(9,[9,4,7,1,0]),(7,[3,3,2,3,0]),(7,[7,6,8,1,8]),(9,[4,9,4,0,0]),(8,[3,3,2,3,0]),(8,[8,4,9,2,1]),(7,[6,3,0,0,0,1]),(9,[9,3,0,3,1]),(12,[1,9,1,3,0]),(14,[0,0,4,5,0]),(8,[3,8,1,6,8]),(8,[4,4,6,7,5,0]),(7,[8,6,4,3,2,0]),(7,[6,9,1,1,9]),(9,[4,7,4,9]),(8,[9,6,7,5,9]),(8,[0,9,7,8,2]),(9,[3,2,0,5,0]),(9,[6,8,9,7]),(7,[1,1,1,8,1]),(14,[1,1,9,1,2]),(12,[2,9,4,2,2]),(6,[2,0,0,8,2]),(0,[0,9,5,2,3,0]),(5,[4,8,1,4,7]),(0,[9,5,4,0,5,2]),(0,[5,4,7,3,0]),(0,[4,8,1,4,7]),(14,[1,1,1,3,9]),(0,[1,0,7,7,0,2]),(0,[0,8,1,4,1]),(7,[9,2,6,8,0,4]),(6,[0,9,5,3,1]),(6,[7,6,9,8,4]),(7,[6,2,1,9,7]),(7,[8,8,5,8,9,2]),(11,[9,4,0,7,1]),(0,[5,7,0,0,9]),(5,[5,4,7,3,0]),(0,[4,0,9,8,1]),(14,[8,8,1,8,1]),(7,[8,0,0,0,9]),(7,[0,8,7,0,9,1,0]),(6,[2,1,2,7]),(14,[4,1,0,5,1]),(7,[7,9,0,8,3,0]),(7,[0,9,7,8,2]),(7,[2,9,4,3,5]),(14,[8,4,5,3]),(9,[5,7,3,9,2]),(7,[0,0,1,7,3]),(14,[6,8,4,7]),(12,[0,3,2,9,1]),(8,[1,1,1,8,1]),(8,[0,7,0,4,7,1]),(9,[5,3,3,2,0]),(7,[3,7,1,7,6]),(12,[6,8,5,9,6,0]),(5,[1,4,9,2]),(5,[6,0,2,9,5,0]),(5,[0,7,9,2,0]),(5,[8,9,8,2,5]),(9,[3,3,0,0,1]),(7,[8,9,7,9,0,0]),(9,[2,5,5,7,9]),(7,[3,3,6,5,1,0]),(8,[3,4,1,2,2]),(8,[3,3,6,5,1,0]),(7,[7,6,8,7,6]),(9,[5,0,7,2,0]),(14,[8,5,3,4]),(8,[2,9,2,9]),(14,[9,6,1,5,7]),(8,[5,7,4,9,3]),(7,[3,7,1,1,8]),(7,[2,9,2,9]),(9,[6,1,0]),(12,[7,0,9,7,4]),(8,[3,5,1,8,8]),(14,[9,4,1,6]),(8,[2,7,1,6,8]),(9,[2,9,7,5,1]),(9,[6,8,6,3,0]),(7,[4,3,6,1,5,1]),(12,[6,6,5,9,2]),(11,[3,8,3]),(11,[2,7,3]),(12,[7,3,0,8]),(12,[8,2,1,8,5]),(12,[1,7,8,4,7]),(18,[4,6,3,0]),(12,[1,3,6,0,1]),(12,[0,8,3,1,2]),(12,[0,3,2,7,0,0]),(7,[3,5,1,8,8]),(9,[9,4,2,0,0]),(14,[3,1,7,4]),(8,[2,9,4,3,5]),(8,[7,6,8,7,6]),(9,[4,5,0,7,0]),(12,[1,7,0,9,0]),(7,[2,0,0,6,3,0]),(12,[9,4,6,2,6,0]),(12,[3,1,8,7,0]),(12,[3,3,7,5]),(18,[5,4,5,0])],#[(13,[]),(14,[]),(14,[8,9,8,2,5]),(13,[0,8,4,3,0]),(13,[6,3,3,4,2]),(14,[3,5,2,3,1]),(15,[]),(13,[2,6,0,9,7]),(13,[5,9,3,9,1,1]),(13,[6,0,0,7,7]),(15,[0,2,6]),(14,[4,1,4,6,0]),(14,[5,5,1,2,8]),(0,[]),(0,[]),(13,[1,8,7,2,6,1]),(13,[8,9,8,2,5]),(13,[9,2,9,2]),(13,[4,8,8,2,8]),(15,[8,4,6,0]),(13,[8,5,8,7,2]),(14,[1,6,0,9]),(15,[2,0,0,0,0]),(13,[5,6,2,5,4]),(13,[5,8,4,3,9,0]),(14,[5,7,1,4,1]),(13,[1,9,3,7,3]),(18,[]),(14,[0,0,2,7]),(13,[3,6,7,3]),(14,[3,6,7,3]),(13,[3,5,2,3,1]),(13,[4,1,4,6,0]),(13,[3,0,4,0,0,0]),(13,[5,5,1,2,8]),(14,[9,3,3,0,2]),(13,[2,7,3,1,7]),(13,[2,4,6,4,1]),(14,[5,6,2,5,4]),(17,[1,8,8,1,1]),(14,[7,5,1,5,3]),(13,[8,8,4,8,1]),(13,[7,5,1,5,3]),(13,[1,4,3,7,3]),(13,[7,5,1,7,1,1]),(13,[9,3,3,0,2]),(13,[7,7,7,5,5]),(14,[1,4,3,7,3]),(13,[2,5,4,6,5]),(14,[3,5,4,0]),(13,[9,2,8,4,8]),(18,[0,2,6]),(17,[1,2,5,4,0]),(17,[9,6,1,6,7]),(17,[4,5,4,0,0]),(13,[0,0,2,7]),(14,[2,4,6,4,1]),(13,[7,5,9,3,3]),(13,[2,2,6,8,4]),(14,[9,2,9,2]),(17,[8,3,7,4]),(13,[4,4,5,9,2,0]),(14,[4,9,3,9,1]),(13,[9,3,6,7,0,0]),(17,[7,3,1,4,4]),(14,[4,8,8,2,8]),(13,[0,6,9,6,4]),(13,[0,3,7,0,5,0]),(13,[1,7,5,6,0,0]),(18,[8,4,6,0]),(13,[5,6,6,2,3]),(14,[2,0,0,0,0]),(17,[9,8,2,7]),(17,[6,0,8,3,4]),(13,[0,5,9,7,0,0]),(13,[0,2,0,9,0]),(14,[5,2,6,1,4]),(17,[8,2,0,4]),(13,[6,9,5,2,0,0]),(14,[8,2,2,5,7]),(18,[3,5,4,0]),(13,[6,5,6,6,0]),(18,[9,3,3,0,2]),(17,[2,2,1,3,5]),(18,[1,7,7,1,0]),(17,[6,7,9,7,1]),(17,[7,3,3,2]),(13,[9,0,9,5]),(13,[2,3,3,6,3]),(13,[0,2,6]),(14,[1,9,3,7,3]),(13,[0,8,9,5,9]),(13,[4,9,3,9,1]),(13,[9,7,7,3,7,0]),(14,[0,8,4,3,0]),(14,[6,3,3,4,2]),(13,[4,9,0,9,6]),(13,[8,4,9,0,6]),(14,[9,0,9,5]),(17,[4,1,3,7,4]),(17,[9,7,1,0,1]),(13,[2,1,6,5,3]),(14,[0,2,6]),(13,[0,1,8,1,1]),(17,[3,3,5,3,0,0]),(14,[0,1,8,1,1]),(18,[5,3,4,2,0]),(13,[0,8,1,9,8]),(13,[3,6,1,8,4]),(17,[1,0,0,7,2]),(18,[8,2,1,3,0]),(18,[4,1,3,1]),(13,[8,5,6,8,5,1]),(14,[6,9,2,7,3]),(17,[5,2,2,6,1]),(17,[0,5,8,7,3]),(13,[9,6,9,1,1]),(18,[6,7,3,5]),(17,[5,8,2,1,1]),(17,[6,2,6,4,2]),(13,[0,5,9,4,5,0]),(17,[4,3,1]),(13,[3,8,5,5,3]),(13,[7,4,8,2,5]),(14,[8,5,8,7,2]),(13,[2,1,5,8]),(14,[2,1,5,8]),(13,[3,6,8,2,3]),(13,[4,2,4,9,5]),(13,[8,4,6,0]),(13,[2,1,3,4,8]),(14,[8,4,6,0]),(14,[5,5,3,4,5]),(17,[1,8,4,3,2]),(14,[0,8,1,9,8]),(17,[7,5,0]),(17,[4,1,2,0,4]),(13,[0,4,6,1,8]),(18,[5,0,1,7]),(13,[2,3,8,9,1]),(17,[1,3,6,2,2]),(18,[6,1,5,3]),(13,[7,1,8,3,9,1]),(18,[4,7,1,1]),(14,[6,5,6,6,0]),(13,[8,2,2,5,7]),(17,[6,4,9,3,6]),(18,[2,3,3,6,3]),(14,[3,6,8,2,3]),(13,[9,7,4,8,2,0]),(13,[2,0,0,0,0]),(17,[2,8,9,7,0]),(18,[6,5,6,6,0]),(17,[9,0,8,3,0]),(17,[9,1,0,5,1]),(17,[3,3,1,8]),(13,[0,2,4,2,5,0]),(18,[1,9,0,2,0]),(14,[2,6,0,9,7]),(17,[3,5,7,2,9]),(13,[0,9,2,8,3]),(18,[3,5,2,3,1]),(17,[0,4,4,4]),(17,[1,7,4,3,0]),(17,[1,5,3,0]),(17,[9,8,9,6,1]),(17,[6,8,3,1,0]),(18,[1,4,0,2,0])]]

private def labelAt (g : Sym) (h : H) : H :=
  if g.val < 9 then act (Fin.ofNat 9 g.val) h else flipped[h.val]!
private def travel (w : List Sym) (h : H) := w.foldl (fun x g => labelAt g x) h

private def inverseTest (v : Fin 10) (j : Nat) : Bool :=
  let h : H := Fin.ofNat 168 j
  (labelAt v ((inverses[v.val]!)[h.val]!) == h) && ((inverses[v.val]!)[(labelAt v h).val]! == h)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice0At0 : ValidOn (inverseTest 0) 0 42 := scanned _ 0 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice0At42 : ValidOn (inverseTest 0) 42 84 := scanned _ 42 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice0At84 : ValidOn (inverseTest 0) 84 126 := scanned _ 84 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice0At126 : ValidOn (inverseTest 0) 126 168 := scanned _ 126 42 (by decide +kernel)
private theorem inverseAll0 : ValidOn (inverseTest 0) 0 168 := (combine (combine inverseSlice0At0 inverseSlice0At42) (combine inverseSlice0At84 inverseSlice0At126))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice1At0 : ValidOn (inverseTest 1) 0 42 := scanned _ 0 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice1At42 : ValidOn (inverseTest 1) 42 84 := scanned _ 42 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice1At84 : ValidOn (inverseTest 1) 84 126 := scanned _ 84 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice1At126 : ValidOn (inverseTest 1) 126 168 := scanned _ 126 42 (by decide +kernel)
private theorem inverseAll1 : ValidOn (inverseTest 1) 0 168 := (combine (combine inverseSlice1At0 inverseSlice1At42) (combine inverseSlice1At84 inverseSlice1At126))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice2At0 : ValidOn (inverseTest 2) 0 42 := scanned _ 0 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice2At42 : ValidOn (inverseTest 2) 42 84 := scanned _ 42 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice2At84 : ValidOn (inverseTest 2) 84 126 := scanned _ 84 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice2At126 : ValidOn (inverseTest 2) 126 168 := scanned _ 126 42 (by decide +kernel)
private theorem inverseAll2 : ValidOn (inverseTest 2) 0 168 := (combine (combine inverseSlice2At0 inverseSlice2At42) (combine inverseSlice2At84 inverseSlice2At126))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice3At0 : ValidOn (inverseTest 3) 0 42 := scanned _ 0 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice3At42 : ValidOn (inverseTest 3) 42 84 := scanned _ 42 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice3At84 : ValidOn (inverseTest 3) 84 126 := scanned _ 84 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice3At126 : ValidOn (inverseTest 3) 126 168 := scanned _ 126 42 (by decide +kernel)
private theorem inverseAll3 : ValidOn (inverseTest 3) 0 168 := (combine (combine inverseSlice3At0 inverseSlice3At42) (combine inverseSlice3At84 inverseSlice3At126))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice4At0 : ValidOn (inverseTest 4) 0 42 := scanned _ 0 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice4At42 : ValidOn (inverseTest 4) 42 84 := scanned _ 42 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice4At84 : ValidOn (inverseTest 4) 84 126 := scanned _ 84 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice4At126 : ValidOn (inverseTest 4) 126 168 := scanned _ 126 42 (by decide +kernel)
private theorem inverseAll4 : ValidOn (inverseTest 4) 0 168 := (combine (combine inverseSlice4At0 inverseSlice4At42) (combine inverseSlice4At84 inverseSlice4At126))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice5At0 : ValidOn (inverseTest 5) 0 42 := scanned _ 0 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice5At42 : ValidOn (inverseTest 5) 42 84 := scanned _ 42 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice5At84 : ValidOn (inverseTest 5) 84 126 := scanned _ 84 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice5At126 : ValidOn (inverseTest 5) 126 168 := scanned _ 126 42 (by decide +kernel)
private theorem inverseAll5 : ValidOn (inverseTest 5) 0 168 := (combine (combine inverseSlice5At0 inverseSlice5At42) (combine inverseSlice5At84 inverseSlice5At126))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice6At0 : ValidOn (inverseTest 6) 0 42 := scanned _ 0 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice6At42 : ValidOn (inverseTest 6) 42 84 := scanned _ 42 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice6At84 : ValidOn (inverseTest 6) 84 126 := scanned _ 84 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice6At126 : ValidOn (inverseTest 6) 126 168 := scanned _ 126 42 (by decide +kernel)
private theorem inverseAll6 : ValidOn (inverseTest 6) 0 168 := (combine (combine inverseSlice6At0 inverseSlice6At42) (combine inverseSlice6At84 inverseSlice6At126))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice7At0 : ValidOn (inverseTest 7) 0 42 := scanned _ 0 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice7At42 : ValidOn (inverseTest 7) 42 84 := scanned _ 42 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice7At84 : ValidOn (inverseTest 7) 84 126 := scanned _ 84 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice7At126 : ValidOn (inverseTest 7) 126 168 := scanned _ 126 42 (by decide +kernel)
private theorem inverseAll7 : ValidOn (inverseTest 7) 0 168 := (combine (combine inverseSlice7At0 inverseSlice7At42) (combine inverseSlice7At84 inverseSlice7At126))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice8At0 : ValidOn (inverseTest 8) 0 42 := scanned _ 0 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice8At42 : ValidOn (inverseTest 8) 42 84 := scanned _ 42 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice8At84 : ValidOn (inverseTest 8) 84 126 := scanned _ 84 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice8At126 : ValidOn (inverseTest 8) 126 168 := scanned _ 126 42 (by decide +kernel)
private theorem inverseAll8 : ValidOn (inverseTest 8) 0 168 := (combine (combine inverseSlice8At0 inverseSlice8At42) (combine inverseSlice8At84 inverseSlice8At126))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice9At0 : ValidOn (inverseTest 9) 0 42 := scanned _ 0 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice9At42 : ValidOn (inverseTest 9) 42 84 := scanned _ 42 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice9At84 : ValidOn (inverseTest 9) 84 126 := scanned _ 84 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseSlice9At126 : ValidOn (inverseTest 9) 126 168 := scanned _ 126 42 (by decide +kernel)
private theorem inverseAll9 : ValidOn (inverseTest 9) 0 168 := (combine (combine inverseSlice9At0 inverseSlice9At42) (combine inverseSlice9At84 inverseSlice9At126))
private theorem inverseChecked (v : Fin 10) (h : H) : inverseTest v h.val = true := by
  have a : ValidOn (inverseTest v) 0 168 := by
    fin_cases v
    · exact inverseAll0
    · exact inverseAll1
    · exact inverseAll2
    · exact inverseAll3
    · exact inverseAll4
    · exact inverseAll5
    · exact inverseAll6
    · exact inverseAll7
    · exact inverseAll8
    · exact inverseAll9
  exact a h.val (by omega) h.isLt

private theorem invSpec (g : Sym) (h : H) :
    labelAt g ((inverses[g.val]!)[h.val]!) = h ∧ (inverses[g.val]!)[(labelAt g h).val]! = h := by
  simpa only [inverseTest,Fin.ofNat_val_eq_self,Bool.and_eq_true,beq_iff_eq] using inverseChecked g h

private theorem inj (g : Sym) : Function.Injective (labelAt g) := by
  have left : Function.LeftInverse (fun y : H => (inverses[g.val]!)[y.val]!) (labelAt g) :=
    fun x => (invSpec g x).2
  exact left.injective

private theorem injTravel (w : List Sym) : Function.Injective (travel w) := by
  induction w with
  | nil => exact Function.injective_id
  | cons g w ih => exact ih.comp (inj g)

private def liftG (g : G) : Sym := Fin.castLE (by decide) g

private theorem standard (g : G) (h : H) : labelAt (liftG g) h = act g h := by
  simp [labelAt,liftG,g.isLt]

private theorem usual (w : List G) (h : H) : travel (w.map liftG) h = walk w h := by
  induction w generalizing h with
  | nil => rfl
  | cons g w ih => simpa only [List.map_cons,travel,List.foldl_cons,standard,walk] using ih (act g h)

private theorem negMem (s : Finset V) (p : V) : p ∈ s.image (fun x => -x) ↔ -p ∈ s := by
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    simpa only [neg_neg] using hq
  · intro h
    exact mem_image.mpr ⟨-p,h,neg_neg p⟩

private theorem reflectHit {b : Box} (p q : V) : hit (reflect b) p q ↔ hit b (-q) (-p) := by
  simp only [reflect,hit,negMem,and_comm]

private theorem reflectFits {a b : Box} (h : fits (reflect a) (reflect b)) : fits a b := by
  constructor
  · intro p hp
    have t := h.2 (mem_image_of_mem (fun x : V => -x) hp)
    simpa only [reflect,negMem,neg_neg] using t
  · intro p hp
    have t := h.1 (mem_image_of_mem (fun x : V => -x) hp)
    simpa only [reflect,negMem,neg_neg] using t

private theorem reflectBoard : ∀ p q : V, bit (-q) (-p) = bit p q := by decide +kernel
set_option maxHeartbeats 0 in
private theorem reflectOval : ∀ h : H, reflect (oval h) = oval (flipped[h.val]!) := by decide +kernel

private def Possible (n : Nat) (S : List H) := ∃ T : Finset Box, T.card ≤ n ∧ family T ∧
  (∀ b ∈ T, ∀ h : H, ¬fits b (oval h)) ∧ covered S T

private theorem replaceMarks {n : Nat} {S Q : List H} (e : S.toFinset = Q.toFinset) (h : Possible n S) : Possible n Q := by
  obtain ⟨T,ct,ok,ex,cv⟩ := h
  refine ⟨T,ct,ok,ex,?_⟩
  intro p q z
  rcases cv p q z with ⟨i,hi,t⟩|yes
  · exact Or.inl ⟨i,List.mem_toFinset.mp (e ▸ List.mem_toFinset.mpr hi),t⟩
  · exact Or.inr yes

private theorem step {n : Nat} (g : Sym) (S : List H) (h : Possible n S) : Possible n (S.map (labelAt g)) := by
  obtain ⟨T,ct,ok,ex,cv⟩ := h
  by_cases typed : g.val < 9
  · let f : G := Fin.ofNat 9 g.val
    have e : labelAt g = act f := funext fun _ => by simp [labelAt,typed,f]
    rw [e]
    refine ⟨T.image (moved f),card_image_le.trans ct,movedFamily f ok,?_,movedCover f cv⟩
    rintro _ hm h sub
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hm
    let j := (inverses[g.val]!)[h.val]!
    have a : act f j = h := by simpa only [←e] using (invSpec g h).1
    rw [←a,←genOval] at sub
    have hr : Function.Injective (permR f) := Finite.injective_iff_surjective.mpr (genFacts f).2.1
    have hc : Function.Injective (permC f) := Finite.injective_iff_surjective.mpr (genFacts f).2.2
    exact ex b hb j ⟨fun p hp => hr.mem_finset_image.mp (sub.1 (mem_image_of_mem _ hp)),
                      fun q hq => hc.mem_finset_image.mp (sub.2 (mem_image_of_mem _ hq))⟩
  · have e (h : H) : labelAt g h = flipped[h.val]! := by simp [labelAt,typed]
    refine ⟨T.image reflect,card_image_le.trans ct,?_,?_,?_⟩
    · rintro _ h p hp q hq
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      rw [←reflectBoard p q]
      exact ok b hb _ ((negMem _ _).mp hq) _ ((negMem _ _).mp hp)
    · rintro _ h j sub
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      let a := (inverses[g.val]!)[j.val]!
      have aj : flipped[a.val]! = j := (e a).symm.trans (invSpec g j).1
      rw [←aj,←reflectOval] at sub
      exact ex b hb a (reflectFits sub)
    · intro p q z
      rcases cv (-q) (-p) ((reflectBoard p q).trans z) with ⟨h,hm,yes⟩|⟨b,hb,yes⟩
      · refine Or.inl ⟨labelAt g h,List.mem_map_of_mem hm,?_⟩
        rw [e,←reflectOval]
        exact (reflectHit p q).mpr yes
      · exact Or.inr ⟨_,mem_image_of_mem _ hb,(reflectHit p q).mpr yes⟩

private theorem follow {n : Nat} (w : List Sym) (S : List H) (h : Possible n S) : Possible n (S.map (travel w)) := by
  induction w generalizing S with
  | nil =>
    change Possible n (S.map (fun x => x))
    rw [List.map_id']
    exact h
  | cons g w ih =>
    have next := ih (S.map (labelAt g)) (step g S h)
    rw [List.map_map] at next
    exact next

private def pairing (h : H) := pairMoves[h.val]!
private def third (i : Fin 4) (h : H) := (tripleMoves[i.val]!)[h.val]!
private def ends (i : Fin 4) := pairEnds[i.val]!

set_option maxHeartbeats 0 in
private theorem pairTable : ∀ y : H, y ≠ 0 →
    ([0,y].map (travel (pairing y).2)).toFinset =
      [(ends (pairing y).1).1,(ends (pairing y).1).2].toFinset := by decide +kernel

private def thirdRouteTest (v : Fin 4) (j : Nat) : Bool :=
  let h : H := Fin.ofNat 168 j
  (h == (ends v).1) || (h == (ends v).2) ||
    (([(ends v).1,(ends v).2,h].map (travel (third v h).2)).toFinset ==
      (tripleMarks (third v h).1).toFinset)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice0At0 : ValidOn (thirdRouteTest 0) 0 16 := scanned _ 0 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice0At16 : ValidOn (thirdRouteTest 0) 16 32 := scanned _ 16 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice0At32 : ValidOn (thirdRouteTest 0) 32 48 := scanned _ 32 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice0At48 : ValidOn (thirdRouteTest 0) 48 64 := scanned _ 48 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice0At64 : ValidOn (thirdRouteTest 0) 64 80 := scanned _ 64 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice0At80 : ValidOn (thirdRouteTest 0) 80 96 := scanned _ 80 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice0At96 : ValidOn (thirdRouteTest 0) 96 112 := scanned _ 96 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice0At112 : ValidOn (thirdRouteTest 0) 112 128 := scanned _ 112 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice0At128 : ValidOn (thirdRouteTest 0) 128 144 := scanned _ 128 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice0At144 : ValidOn (thirdRouteTest 0) 144 160 := scanned _ 144 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice0At160 : ValidOn (thirdRouteTest 0) 160 168 := scanned _ 160 8 (by decide +kernel)
private theorem thirdRouteAll0 : ValidOn (thirdRouteTest 0) 0 168 := (combine (combine (combine thirdRouteSlice0At0 thirdRouteSlice0At16) (combine thirdRouteSlice0At32 (combine thirdRouteSlice0At48 thirdRouteSlice0At64))) (combine (combine thirdRouteSlice0At80 (combine thirdRouteSlice0At96 thirdRouteSlice0At112)) (combine thirdRouteSlice0At128 (combine thirdRouteSlice0At144 thirdRouteSlice0At160))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice1At0 : ValidOn (thirdRouteTest 1) 0 16 := scanned _ 0 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice1At16 : ValidOn (thirdRouteTest 1) 16 32 := scanned _ 16 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice1At32 : ValidOn (thirdRouteTest 1) 32 48 := scanned _ 32 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice1At48 : ValidOn (thirdRouteTest 1) 48 64 := scanned _ 48 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice1At64 : ValidOn (thirdRouteTest 1) 64 80 := scanned _ 64 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice1At80 : ValidOn (thirdRouteTest 1) 80 96 := scanned _ 80 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice1At96 : ValidOn (thirdRouteTest 1) 96 112 := scanned _ 96 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice1At112 : ValidOn (thirdRouteTest 1) 112 128 := scanned _ 112 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice1At128 : ValidOn (thirdRouteTest 1) 128 144 := scanned _ 128 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice1At144 : ValidOn (thirdRouteTest 1) 144 160 := scanned _ 144 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice1At160 : ValidOn (thirdRouteTest 1) 160 168 := scanned _ 160 8 (by decide +kernel)
private theorem thirdRouteAll1 : ValidOn (thirdRouteTest 1) 0 168 := (combine (combine (combine thirdRouteSlice1At0 thirdRouteSlice1At16) (combine thirdRouteSlice1At32 (combine thirdRouteSlice1At48 thirdRouteSlice1At64))) (combine (combine thirdRouteSlice1At80 (combine thirdRouteSlice1At96 thirdRouteSlice1At112)) (combine thirdRouteSlice1At128 (combine thirdRouteSlice1At144 thirdRouteSlice1At160))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice2At0 : ValidOn (thirdRouteTest 2) 0 16 := scanned _ 0 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice2At16 : ValidOn (thirdRouteTest 2) 16 32 := scanned _ 16 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice2At32 : ValidOn (thirdRouteTest 2) 32 48 := scanned _ 32 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice2At48 : ValidOn (thirdRouteTest 2) 48 64 := scanned _ 48 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice2At64 : ValidOn (thirdRouteTest 2) 64 80 := scanned _ 64 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice2At80 : ValidOn (thirdRouteTest 2) 80 96 := scanned _ 80 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice2At96 : ValidOn (thirdRouteTest 2) 96 112 := scanned _ 96 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice2At112 : ValidOn (thirdRouteTest 2) 112 128 := scanned _ 112 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice2At128 : ValidOn (thirdRouteTest 2) 128 144 := scanned _ 128 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice2At144 : ValidOn (thirdRouteTest 2) 144 160 := scanned _ 144 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice2At160 : ValidOn (thirdRouteTest 2) 160 168 := scanned _ 160 8 (by decide +kernel)
private theorem thirdRouteAll2 : ValidOn (thirdRouteTest 2) 0 168 := (combine (combine (combine thirdRouteSlice2At0 thirdRouteSlice2At16) (combine thirdRouteSlice2At32 (combine thirdRouteSlice2At48 thirdRouteSlice2At64))) (combine (combine thirdRouteSlice2At80 (combine thirdRouteSlice2At96 thirdRouteSlice2At112)) (combine thirdRouteSlice2At128 (combine thirdRouteSlice2At144 thirdRouteSlice2At160))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice3At0 : ValidOn (thirdRouteTest 3) 0 16 := scanned _ 0 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice3At16 : ValidOn (thirdRouteTest 3) 16 32 := scanned _ 16 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice3At32 : ValidOn (thirdRouteTest 3) 32 48 := scanned _ 32 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice3At48 : ValidOn (thirdRouteTest 3) 48 64 := scanned _ 48 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice3At64 : ValidOn (thirdRouteTest 3) 64 80 := scanned _ 64 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice3At80 : ValidOn (thirdRouteTest 3) 80 96 := scanned _ 80 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice3At96 : ValidOn (thirdRouteTest 3) 96 112 := scanned _ 96 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice3At112 : ValidOn (thirdRouteTest 3) 112 128 := scanned _ 112 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice3At128 : ValidOn (thirdRouteTest 3) 128 144 := scanned _ 128 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice3At144 : ValidOn (thirdRouteTest 3) 144 160 := scanned _ 144 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem thirdRouteSlice3At160 : ValidOn (thirdRouteTest 3) 160 168 := scanned _ 160 8 (by decide +kernel)
private theorem thirdRouteAll3 : ValidOn (thirdRouteTest 3) 0 168 := (combine (combine (combine thirdRouteSlice3At0 thirdRouteSlice3At16) (combine thirdRouteSlice3At32 (combine thirdRouteSlice3At48 thirdRouteSlice3At64))) (combine (combine thirdRouteSlice3At80 (combine thirdRouteSlice3At96 thirdRouteSlice3At112)) (combine thirdRouteSlice3At128 (combine thirdRouteSlice3At144 thirdRouteSlice3At160))))
private theorem thirdRouteChecked (v : Fin 4) (h : H) : thirdRouteTest v h.val = true := by
  have a : ValidOn (thirdRouteTest v) 0 168 := by
    fin_cases v
    · exact thirdRouteAll0
    · exact thirdRouteAll1
    · exact thirdRouteAll2
    · exact thirdRouteAll3
  exact a h.val (by omega) h.isLt

private theorem tripleTable (i : Fin 4) (z : H) (a : z ≠ (ends i).1) (b : z ≠ (ends i).2) :
    ([(ends i).1,(ends i).2,z].map (travel (third i z).2)).toFinset =
      (tripleMarks (third i z).1).toFinset := by
  simpa [thirdRouteTest,Fin.ofNat_val_eq_self,a,b] using thirdRouteChecked i z

private theorem appendThird (a b c : H) : [a,b,c].toFinset = insert c [a,b].toFinset := by
  ext x
  simp [or_comm,or_left_comm]


private theorem mapRespect (f : H → H) {S Q : List H} (e : S.toFinset = Q.toFinset) :
    (S.map f).toFinset = (Q.map f).toFinset := by
  ext x
  simp only [List.mem_toFinset,List.mem_map]
  constructor <;> rintro ⟨y,hy,h⟩ <;> refine ⟨y,?_,h⟩
  · exact List.mem_toFinset.mp (e ▸ List.mem_toFinset.mpr hy)
  · exact List.mem_toFinset.mp (e.symm ▸ List.mem_toFinset.mpr hy)

private theorem mapTravel (S : List H) (u v : List Sym) :
    S.map (travel (u ++ v)) = (S.map (travel u)).map (travel v) := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro x _
  simp [Function.comp_apply,travel,List.foldl_append]

private theorem placeThree (a b c : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ w : List Sym, ∃ j : Fin 20, ([a,b,c].map (travel w)).toFinset = (tripleMarks j).toFinset := by
  let u := (firstMoves[a.val]!).map liftG
  have start : travel u a = 0 := (usual _ _).trans (startFacts.1 a)
  let y := travel u b
  let z := travel u c
  have yn : y ≠ 0 := fun he => ab (injTravel u (start.trans he.symm))
  have zn : z ≠ 0 := fun he => ac (injTravel u (start.trans he.symm))
  have zy : z ≠ y := fun he => bc (injTravel u he.symm)
  let i := (pairing y).1
  let w := (pairing y).2
  let t := travel w z
  have pairs : [travel w 0,travel w y].toFinset = [(ends i).1,(ends i).2].toFinset := pairTable y yn
  have out : t ∉ [(ends i).1,(ends i).2].toFinset := by
    rw [←pairs]
    have e0 : t ≠ travel w 0 := fun h => zn (injTravel w h)
    have ey : t ≠ travel w y := fun h => zy (injTravel w h)
    simp [e0,ey]
  have both : t ≠ (ends i).1 ∧ t ≠ (ends i).2 := by simpa using out
  have mid : ([a,b,c].map (travel (u++w))).toFinset = [(ends i).1,(ends i).2,t].toFinset := by
    rw [mapTravel]
    simp only [List.map_cons,List.map_nil,start]
    change [travel w 0,travel w y,t].toFinset = _
    rw [appendThird,pairs,←appendThird]
  refine ⟨(u++w)++(third i t).2,(third i t).1,?_⟩
  rw [mapTravel]
  exact (mapRespect _ mid).trans (tripleTable i t both.1 both.2)

-- A base-ten word uses digits one through ten; zero terminates the word.
private def decode : Nat → Nat → List Sym
  | 0, _ => []
  | n+1, code => if code = 0 then [] else
      Fin.ofNat 10 ((code-1)%10) :: decode n ((code-1)/10)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def fourthCodes : Array (Array Nat) := #[#[0,0,0,0,1,5,11,55353559,10185374,8042182,338171,338172,160757666,4533165,33577040,33577036,6878696,6878699,6878736,6878720,40024531,80890845,2361323,116546024,338188,8238635,6136587,40024529,20260077,6136600,15668424,338207,46976756,29867207,22358257,4765908,68802768,8640277,65247755,30125378,84968984,96020412,35556461,128533842,210590564,29036637,1868824,38186817,8640290,4047748,4858943,146241743,54059986,3531959,44298805,1893304,109420874,10729449,8238638,4060895,43328660,25341083,20260110,32070982,25411539,185875863,57591810,91756292,40950457,38186850,1898726,19487080,94006192,31962643,111027473,8242047,25704916,7278948,24151972,9610706,25411567,43328673,10669183,38808126,30125362,8238636,59178644,511842,53697778,11947906,9819560,3331160,4533163,46974176,11947885,27208341,141441689,37655486,6617674,4644409,35265782,284106554,24712919,108319386,30125397,1955939,24271119,20804488,24833991,164563815,18843649,312550498,16631234,20846234,146241751,2669672,96751740,7278967,39965872,2466270,15677792,15677794,6009659,6009657,10729423,93341579,38558361,54782287,63743143,160677318,51062964,100774843,30914103,10777157,196304990,27564855,125041278,157460458,7045213,97478858,130376650,48250055,221167957,35679258,24712916,19214903,75340020,32070991,16271236,31840518,16271243,22757298,11421914,21486496,51218931,31260093,113934137,31962616,29601158,76147113,12437238,24271116,142225485,145239048,58835458,32522433,231475628,70787144],#[0,0,0,0,2,6,12,55353561,10185372,10185382,8042186,10185376,15971578,1637765,33577041,33577037,33577047,6878701,6878737,13235470,122876389,3661152,13235494,203096523,40561942,79910132,79571237,103298977,20260094,11010734,15668429,58559,65152187,10297803,13739167,4765880,133651256,47562592,125137997,60145902,165497602,141097628,103960557,19257202,31818892,3331207,321498198,38186834,37451759,4047720,41370951,4388529,9377346,8113060,4388545,41530060,30640918,127186735,3581261,40561940,24383165,22459516,114452559,127186759,47562414,23526124,40866633,138867273,161845734,18541774,22438176,19487082,582812067,71659807,31013318,99111148,16011422,17368227,70966557,5512327,7063327,89258773,38485414,5816713,40561946,511846,59178642,59178652,132948724,80090174,9819562,511882,80090150,83197408,170425,170413,6112708,183301298,17696844,56148653,3616262,233441372,16040475,13750261,4393604,1955944,80550325,57856001,36179601,9819395,9514418,18189744,24383189,10916162,33830976,253447398,96975233,465702,7278083,19132988,15677802,368727,40561952,6009667,93341557,40561721,21482787,79910121,63743148,160677358,72326671,51062942,95931033,90200094,10576732,15981924,125041273,25853413,153944350,193851890,125728334,25058607,95615904,11439880,72343890,19214898,100528455,4756920,1231450,71356937,39340537,8577627,14770428,69889176,240715141,100181146,66412661,32588652,4756908,76147153,12437243,10889980,70152355,8097283,139842310,257509132,95912371,9589853],#[0,0,0,0,3,4623393,8798870,3661068,8042173,8042170,1021783,44390798,31002656,3661065,6249593,6878688,1009325,17547218,8588826,2617665,2114298,1009328,6788213,11554291,11735203,6003318,5973943,157693,3740503,39946718,10778283,3049603,7649023,7975535,27202433,4765905,76795520,7328718,4452083,1612343,5210898,2203700,22980893,88560698,55584793,60742338,2223910,103857788,77365063,650820,4656058,18366193,38136038,12894731,8728886,14361366,15194206,737438,138286,377986,2788988,59091,5331923,3752018,8682318,13809313,10896488,1876953,5446133,30715918,73471583,6090268,4623390,10911755,5589240,6788210,12214360,15478510,2977920,4656055,23984570,2114295,5433070,41410630,21111228,23333623,511833,511830,2617668,13754318,4999393,3187351,13754315,653581,3428885,20985311,13258276,9692856,3321301,10734435,20804088,64517143,1861540,7423285,5804273,38219468,7892110,23346415,16117110,17299101,15304421,36828033,9955313,17271803,36791843,59391323,27258598,25309735,28137490,5533180,97564018,11368133,44930833,4994228,3904533,33661643,26519053,2024298,25148865,5267160,95425283,6914178,13899650,3553438,1554998,921438,2696436,7401841,21744831,42858406,5695463,43588508,2977923,2048071,196506,2011881,496366,3553435,1021780,1554995,14710530,16814720,27787210,5072815,172360,11042050,30712158,3929443,2262215,1141970,1318925,6273371,8515741,3833131,642536,921435,4652870,8353885],#[0,0,1,2,0,8,3499393,55353562,3499386,3499387,24271037,8112928,13750102,46976762,95615861,3166415,46976758,132948704,3166414,55353582,82234084,3661164,2361325,15858157,8112930,14151958,83793951,22310475,8112929,13750122,41420669,8112932,46976759,28917989,13739169,1729910,133651252,8894773,24271036,18541760,172565262,26993782,71801924,228780,16619245,37655497,5065054,2361392,24492235,33752186,21220094,199951889,30233367,5065030,31619849,48009472,25168672,162239771,31362185,18541758,111027459,22459519,31362184,32070957,236804392,91429822,77969365,91756295,7278954,18541759,22438110,107436767,6181740,20613842,111027471,80606069,97478852,8894774,77586959,16131885,32402887,102225382,160744377,5816712,77867486,77867487,83793958,8042266,26993762,5357830,61158142,162239772,71801923,199951892,24492232,5357827,152170,25676822,23608645,57741009,120753169,29036639,51121945,5227697,92075624,37118547,71801927,15181882,146241804,282558955,1006677,168999590,11586949,34035384,18840457,9123082,192876140,7278966,59171719,2466262,10729397,10729396,3166413,83793952,9305782,18541762,24271043,368811,2318842,6995075,144562880,3166417,141219294,6181737,18214009,91429842,125041275,40574457,7045212,330016970,33752174,183782554,22102472,11439875,64672039,197573324,28918001,54655869,51828825,6410452,6995072,17479664,5417867,232298612,98992982,118086450,95615862,29601093,8894777,117453742,31157104,18840437,57740985,61126600,56317872,31362187,34330104,4722967],#[0,1,0,3,0,6187788,55353546,20303298,18,15993871,1249278,10185394,62132144,76303331,39946023,1898583,11274601,132948689,21743869,20384141,7880744,1898566,142737826,21436501,20303296,64229496,317697206,17258671,1249279,51786011,167281701,55376581,1898568,92038515,9760117,15778232,34083077,30865688,7880743,11108004,1978313,2203678,29746788,13131589,6187786,62330226,16039086,40414596,77365056,1846966,6187803,15478528,18366214,38106214,45002131,4050834,15193280,1907513,11934713,18712207,31860149,17815212,20303313,32318399,21687481,11934711,47778086,5347209,44715096,41564704,49089386,3042346,4623396,51664340,14885141,162503527,9618163,15478511,4421194,27858546,10896540,5446185,9235366,31534240,1137419,40421899,29036619,6249677,23896699,19476819,25203064,24271095,3266536,201179565,5523006,89357165,21162515,48470889,56600009,13601182,247518239,109420724,17989351,7428151,72847945,82977855,45249102,7958127,25407596,165960350,118115525,40009515,30827360,232789849,94084859,106972024,173434254,47695166,63185007,40609511,97564011,10729414,107436596,112969436,36958451,2780321,43108403,368812,3324172,77205080,29047886,11390926,22169987,43108401,192765331,1907514,8094141,5107080,99928875,39175288,40414613,27879249,19476818,28548999,12298864,4409876,20415450,16331566,4994280,42243371,27161383,17813322,45291637,125538262,7883176,4497490,7282909,212569039,16615997,23471836,30650681,94992429,108297659,79407500,26339330,11927696,31506081,22816721],#[1,0,0,4,0,9,18933958,6136563,19,52006914,18778149,10185392,45427389,5653872,6002614,4968880,116545902,216606552,6002606,6002609,128596721,98843670,282516567,11887724,16498649,23762970,16498646,11887715,16498654,6136598,68802617,5653881,52006913,3880139,81466368,23267679,98843644,103546912,96279274,17165596,35063887,175331859,6002624,24811539,3266565,5653875,4851640,13860087,32904244,71289920,89523976,2466156,48753372,45427397,2137895,74264524,71176654,4446923,4446925,32071010,6322225,11778930,15726935,10676342,35342468,2727205,31626176,5653889,39429767,5675279,3361045,3340615,23762986,465599,12136854,83886631,3880140,35063904,35282071,45383230,66511401,115376183,166195635,124404372,9191564,2137849,18778148,3440258,9191556,9191559,24492264,119208941,65402652,2466149,32904235,189453010,18933993,96279282,48698176,334188332,4644345,96632002,2466175,23762979,71289894,55135252,24271124,35063896,145207540,189453019,74264550,61723745,16353459,21220140,201179577,115712419,189453026,21742231,31791596,47092705,10729415,10729413,4397815,2727195,4968870,63743089,46976765,368806,10412404,35844661,60554139,12737266,13749490,44930889,127881450,11887731,107666952,2821523,43660940,25042847,22861616,13302285,49228999,6322235,45190791,30965101,98741710,32070988,3340593,26445371,31586044,17479685,18912052,5109511,50407899,31396854,113934167,29601125,100193750,32904251,15015859,18802614,4855645,67893493,48698182,8408911,59578055,130285602],#[5,0,0,7,9,0,15,6136560,22,34,41,47,1219932,574387,6878718,16034764,47959510,16034770,16034760,16034762,47959539,1290242,47959527,47959546,6136589,722437,6136577,6136602,2821457,6136596,71963,722438,16034777,16034796,16034789,116696392,114818698,7455147,4393629,61034440,6002691,7455145,7455149,7455155,61034469,61034457,61034476,2425267,19257148,7818322,7455162,722460,7455174,7455181,88242548,126945265,3368210,3370849,3370845,32071006,22864095,3370847,6152369,3370855,3370874,10412450,3370862,3370881,18992607,31007379,17479697,116176,22864112,22864131,22864124,14429988,14430010,98823047,31791667,4310403,118167962,31007383,24664987,103622925,1219952,67645225,20044334,20044340,20044332,20044330,9819582,67645242,67645254,67645261,952306,19231999,122711903,202127640,114818720,20044359,20044347,20044366,6885455,23763013,4393633,3440198,87014012,19232003,69933795,18968170,178652732,10676318,16717033,210344832,249394130,76117582,13056057,219250392,9265248,25071426,28413622,67837925,28413620,28413624,8786213,28413630,4533242,67837954,67837942,67837961,7045203,3246793,71059862,28413637,20275892,28413656,28413649,2821458,96703062,16783916,10777242,57467221,4397952,2437724,51017160,45409828,98741740,116157,17072152,68538763,54051555,87470598,15602075,61581425,12841413,63076025,29601143,8238699,93552176,13302317,6009817,2821480,335103095,15347757,11371577,8408843,37369375,34782337],#[14,15,0,16,17,0,0,6136569,26,38,3661104,48,68812741,3661099,55353573,55353589,65152154,68812742,103960501,103960502,20384259,3661126,13235526,20384265,6136593,218344174,6136581,6136603,487376176,218344179,26352948,3661202,65152183,46366554,72271557,4765909,189261599,26352949,15971621,20568271,218735268,55135292,103960532,68812745,103120233,10844908,70412934,6002678,5403254,35404497,44392083,76303488,89329548,113196354,113196361,3319118,134400472,10729452,61723752,60178418,45029186,44392019,20260136,487376180,61854053,64229658,26353013,1249404,6410486,17479680,12193115,106913323,38712853,22310549,307110103,1249411,19401770,31791676,31791673,50127757,97221347,13241516,25261762,3673749,10185449,61723749,6878785,26352950,68812743,55135289,9819546,1220008,1220011,50807588,952304,463772796,122711910,55376308,41196368,3491286,3491283,4732313,89672664,35413510,120852864,55135291,10261218,30384725,148581070,49226829,28131305,61723751,199235704,7376810,246695214,104576842,43478679,465713,31791662,8716839,10729422,10729421,63743094,93341574,93341558,128292417,1637824,435302377,63743123,9574954,4995062,4995063,23167183,44930916,218344201,15198050,15198044,3056059,80914908,49787307,37309461,23622978,4995065,4397935,8970120,4397942,8831752,32070993,44182217,22459554,6522403,17479687,10955207,48264752,7016836,24851949,29601150,65542266,305861749,3156677,3156685,5275913,61781938,43493762,32990864,69223880,39443780,21016045],#[21,22,0,24,438534,0,26,438531,0,39,46,17132462,114818672,3661106,56,114818674,55353643,55353617,39946063,55353608,103733760,69130005,3661176,28209933,438549,64229536,9112881,88242541,109181981,1249312,438532,438536,28209942,95777428,108995005,194558019,114818676,61115568,37925321,37925322,70412925,194557992,114818671,6787395,69130007,17445755,58597603,8390582,19519256,37925349,17445759,6076450,6076452,28209968,114818689,82629,7853169,64229606,8238755,10777209,512374320,6352357,61115565,6352348,6076453,438566,17132464,55376647,41370741,30329732,6522386,93934362,55376638,17132466,55376673,95752753,42763024,8428885,8338182,14885297,419570050,6053092,6076497,45853356,10185438,103733764,50096236,10185493,1531371,512374324,9819549,1531372,65504018,22299201,94066209,54442598,28131292,145685390,69130006,113034413,17132486,11010869,20346491,109102398,74412894,653683,69130052,248707982,40442010,129048760,194557991,17132496,54409510,47788338,143709697,8390589,1261707,47928189,37577829,79980330,15677850,77205077,61115567,15677854,77205075,6352383,67676820,10777182,10122918,17132479,23167145,5696797,77205122,17132461,110958856,80333700,110958857,28015408,94862325,1783327,6076534,1847007,1847014,34695072,95752698,1847019,20415530,37577817,50324719,36504351,9414244,122226711,110958884,84865042,24086700,34695084,113934265,10777181,61115612,8390594,33198645,44923688,335103094,19983174,5110006,42920597,117546920,10099113],#[0,28,29,30,438540,31,33,0,0,23708006,9112860,9112861,31002641,9819503,55353601,24289890,90147737,1715100,23708008,55353606,101003290,23708005,58597555,1715107,47992671,62132148,9112863,9112858,31002638,98781811,438538,438543,13739183,92038516,35109851,7081097,176283227,29026822,29026785,23708003,53448690,170591228,24142794,12826146,1531329,17445776,52903527,94899191,71982293,77579201,16039066,52903490,18850594,53448727,102243123,18850595,7853158,28015360,48981901,24142802,90147700,3022243,47992670,28015367,9476643,46332421,139425555,30445730,38729936,47642873,2257141,92843713,55376636,49215437,101003327,46332426,71315375,7081090,53278878,14885298,48609596,88595919,38729941,7592778,27683265,49215400,13601165,28148596,1531330,176283190,13601151,1531337,139425592,27683268,40847860,30581168,77579196,2804456,242688878,24289927,3022246,35109848,18850602,13601156,24142795,59728233,94263966,32265949,73794393,4065178,61953131,42350673,2789181,126618618,52165356,3022259,65550,21570810,125922563,101579434,15677871,1715099,16824424,20568456,20792150,52797072,52797035,27683263,16824447,98781808,77579210,13235598,61887311,20792164,16824410,32423266,47992668,20792187,387949126,3881408,23708004,20415536,842399,842386,5560951,43389620,5560948,25534241,50324708,97189803,38729950,209236173,52165361,27970384,28377098,12298885,168570113,54491881,115213276,30456633,6677739,91506343,94263975,842383,21492085,4190264,8577898,47802980],#[35,36,0,3661100,37,38,0,3661102,10185407,0,9819512,9819513,35011521,3661101,62,93041303,117984159,110672662,87959926,93041259,701122,3661127,117984203,217656191,68802639,21462830,16498689,54510410,16498690,54510409,68802640,21462829,101661552,81466388,11289952,17992641,69837178,128663329,117984160,82398409,11289930,15971655,93041263,108727514,151887614,101661533,701120,36829314,103624068,228827,12434675,30860334,23948500,76303483,10291983,62648334,7280468,71384368,55006045,55006085,55006043,71384370,12355436,31626247,24042327,23021381,151887613,108727513,228176435,108727530,21859595,55006060,17747093,23021433,81432093,12355488,9045754,9514609,78261509,68876062,71430512,60726268,82464293,17830825,10185432,11700062,101661573,11289929,35870282,11289973,9819537,28942261,101661529,574941,55006063,5508350,18097961,48841836,10555915,109351488,93041282,117984182,6885366,54492383,19693583,4775549,10261212,11386376,28196161,29492184,29060973,151887630,60726245,71384385,51898705,18098001,6556446,39663904,228176458,5028965,71384369,55006044,11289933,117984163,93041260,49008904,101661530,435302374,10876150,1637830,36829313,4968954,5457342,5348955,43249064,33328760,6136713,338323,3192408,37111589,10317606,63779404,25022496,9762803,374318,40505269,20652234,272678637,110672692,58789879,2455679,51898728,47771713,39512865,16766301,4699286,4775548,19693584,46643207,271297786,3018496,104886073,1302289,17483259,15827684,21859618,26116925,8365519],#[66,67,0,3389471,68,70,71,74,29224196,79,196526,0,28990610,107,0,1213841,28990619,1285281,28990608,28990611,28990606,54421,8292276,28990614,58583,58585,58586,58622,6271277,6271289,33690140,58589,33690138,33379471,33690144,1730028,10846739,37451783,20985372,20985336,29224200,49646975,19918201,44524111,29224204,29224198,50332606,60659210,37451789,19918237,18457203,18457205,44524108,939700,44524114,18457209,30874605,14640098,1213846,1213882,29245348,59378226,23292095,6271278,29245354,29245350,33438929,33438923,14640104,14640100,6271284,6271280,1954430,6271281,12905665,33438926,6271317,3733145,3389476,1699949,3389512,7030566,4447569,2406570,50332605,20985339,20985333,59178711,10846728,19918198,10846730,21268038,21268041,19918204,21268077,20985335,10846734,21268044,55396150,13299290,10846731,18457206,10846767,87540960,196539,196527,2398368,46640150,7030574,1009260,4672933,7030565,9902263,8292280,9902269,7030569,7030563,2532789,27617840,19148910,1285283,1285286,1213843,14640101,22782417,23292096,30914085,1213849,15677960,22782381,1285289,1213845,1285322,7663659,7663655,7663653,4674790,22782378,51691375,22782384,196534,3389475,196528,1847059,196530,13045623,13045629,5200273,1213842,6799425,1213854,7663664,3434953,55359355,3081725,7971605,196531,196567,8396979,24898420,8292281,3472554,1704155,27022115,6435880,29886530,23854785,4679983],#[72,73,74,75,76,77,78,0,31002682,80,26264380,0,26264382,108,0,8588895,16351184,26264377,8588896,16351198,16351180,26264379,60786112,26264381,141,35439103,31002688,31002718,31002683,31002690,2808178,2808176,28990720,20184988,2808184,12802983,20184974,34233775,60786148,163264268,11195546,34233792,163264254,60786120,745591,34233778,60786118,11554405,155556288,60786113,92038610,20185000,142216974,12802965,7613685,36209414,163264280,1472235,210914114,11195545,11195547,5942648,36209418,12802964,27399315,12802962,2808213,4674815,28835822,1597981,34233820,142216978,59573175,83248491,10764851,126669153,4785507,5765233,58968238,10764857,177521317,36115716,12802970,36115712,11195548,35439138,155556330,65081058,3390540,36209417,3487562,3487564,77500156,13480500,210914112,28835823,142216977,10261470,7946741,4766006,4785509,4785508,36209415,155224990,110085248,142216975,19975212,9299163,177521319,3487568,25553645,9886670,11195549,1597985,1644991,1335726,52739631,9224210,5112657,1335724,55353700,8588899,28835819,26264385,26264413,26264383,16351210,9230015,3487565,8588913,11195544,8588925,26264378,1931166,28835821,10261428,3487567,4674770,35012575,4674773,37925409,99107418,12802961,3487583,43389623,26264446,2707615,13869210,28835820,12802968,7129868,7129869,179781557,6401143,8693796,47839390,66681408,7129867,3487570,1616067,1616071,82433277,9430293,19975206,43722895,39114089,3385642,6771750],#[0,84,85,87,78696887,44185025,93,98,100,103,15858132,15858124,109,0,0,4439490,15030234,367640,61114896,3428981,367627,367625,10357953,212664528,15858136,15858145,15858126,189,15858125,27505204,54169012,10357958,78696891,13992969,21969565,16933967,2390541,44185026,44185024,5403297,367649,5403301,13929494,367643,367638,10357963,337177,61114895,10357947,367624,44185036,18304577,96781657,48050882,51616774,119669670,212664534,41370960,4439484,15877395,83886739,21343291,15877415,949501,58382657,10357969,9406465,212664523,16933966,4439577,27505196,949502,4330310,12905675,12905679,12905676,45458818,24247027,17281089,71658182,367729,15877396,7400373,54025995,7053717,325052407,11750173,21343273,3428976,3428984,10357945,126044729,3428989,67257568,3428973,51740998,98578869,16933965,27505193,4766010,20985206,57462533,57462543,50713590,151422893,10357944,10358049,13929511,13929493,47925629,8833160,14416989,14633130,44185045,64420957,148206251,22185774,55145315,202900610,3176705,104648919,15677963,51740988,15030233,9157803,2390524,212664510,9157814,2318866,2390523,9157806,78696888,212664509,52648906,61114915,75537162,33075980,13992990,39217244,347325429,75222027,67257662,10357960,92214894,67257578,119669649,686233543,36531435,4439493,28618185,4439483,108487221,45865165,61216300,49119675,221823749,2390525,3429076,230326738,24408216,10346531,71155389,15649566,19016145,66083116,107567231,33896628,142961284],#[84,0,86,88,89,92,94,72319693,68802685,37755890,26205885,4118461,28990632,0,0,4118465,15042200,28990628,27655359,27655364,28990624,13235570,4118470,319884203,68802680,47837162,35944745,190,4118482,15858143,26162642,319884199,4118460,26205875,72319689,8330152,74795673,71053065,60835482,49646979,72319697,83122900,11386330,11386329,15718782,118362305,37755895,15718772,94614163,29738218,47837172,27308624,12440138,7872702,33926692,139712302,6294140,26205880,145016940,37054907,23550465,72319694,27655362,71053064,296573938,26205876,35140908,235670308,27655354,157929825,147823099,7852948,1974174,24735804,22088933,235670304,139712292,54948109,147823100,5673513,38414959,37054908,21502714,32986447,7053715,325052413,3259625,90716669,44392079,90716668,242943,35944750,118362300,3982963,15042222,27655356,24302869,75026419,75026427,44740414,149876124,90716664,68343497,8330153,3660092,90716672,16496744,83122899,60835492,24747793,15120118,24513513,27655358,7631055,28599913,83655478,75026423,27655460,16444797,186442397,44392080,15677964,145016945,15042205,994898,2261514,15030222,15030232,117331380,2261515,33054033,319884207,15384602,29338082,10704150,39658,17474802,26162652,4866829,68343507,117520657,9427243,3259633,5328113,1611824,23550473,42491267,38757354,235670312,117331379,15384612,38723737,5071753,23320168,9943545,69112302,21343278,43882704,43831873,233994844,24302870,28794999,36284437,44766537,20511025,13590722,31921202,6861043],#[93,94,95,96,97,11398065,0,21190748,54169003,37724412,106,949495,45349219,0,0,10346441,32584488,949493,44676413,413471,367636,367635,677637,2261501,1953182,11609329,11398063,13739231,1953179,22846562,42202335,191456003,11062718,11062722,48443936,21796579,19383598,99405798,32566394,5403302,10873074,21190752,10873073,10873077,59933788,53743186,37724408,7168770,367637,367634,86494431,14664191,1363656,20510979,17149307,1953178,21796580,34771633,7168772,949494,23550472,45349218,7168769,949497,1605236,37724410,42202336,80748208,44676416,8197696,10346438,19383600,38396362,12905674,42202333,19383601,11062720,1207844,40952372,40952369,30178891,47890273,11637861,15094937,15866451,6835627,3117931,32584492,32566393,10873076,11398064,11398066,7168768,43449243,51740984,21190750,113427077,75026428,20837075,13730054,5003332,48443933,42202334,42202337,26941519,10873075,9944686,83122883,7168771,57746967,23977006,570066,63395808,43449245,6424142,171736,34771636,14137321,9943502,6975456,11609332,57754,47974403,21190751,14085759,2261498,2261499,40801266,40801263,2261502,51812423,10346440,2261500,3294651,1953180,48057447,21581642,21796578,46179571,11062721,10573302,45200561,88697083,5328111,40952370,1953181,7996296,18412676,11062719,47974407,83540243,4487037,23430631,26226891,6140729,12239687,32566397,5888821,21190749,24408222,11609328,38726546,1304664,6273041,3753367,6603679,6195487,47552206],#[122,6271567,123,124,0,125,127,128,129,76212272,157302547,0,29179845,6271572,29179846,6271570,0,76212269,157302545,76667471,240521448,29179848,15030261,76212267,76667473,6271573,83794073,232759641,240521449,76667470,58666,240521452,6271569,6271568,17114286,6271574,13042422,155556290,83794079,240521450,29179867,2203749,2203748,2203746,2203747,5653995,210328658,20384293,76212273,155556291,48019164,108247498,57499999,147182065,114918960,38395212,25821722,6067621,5653998,232759640,33134215,52650732,45179139,45179138,315722888,83794078,21430327,240521454,6067620,76212270,32095518,72840099,147182066,105632893,80842085,166727036,41819859,3287804,19273260,44332480,34679157,94461039,25526634,6925212,33134216,23562198,83794075,76212274,106529224,91376146,232759643,20498973,240521453,970234,52007086,970233,59597380,210328655,91376145,4766005,57745579,970231,970232,5654017,19790025,89065909,315722889,223037765,810480,20971607,26607636,9498697,17060965,25536010,108247499,9431484,324409009,14514980,35006066,254736,3082652,210328656,15030260,83794074,2318921,157302543,83794077,157302549,15030263,157302548,3287801,76212268,157302544,13353374,3435152,5653996,143619514,13993016,3660329,59451626,1715235,13930769,61158221,1190668,19977790,4390234,80114476,17368345,36261356,3287802,15030282,47080804,16094180,110786724,4373111,128979250,1231557,80114475,8786387,3287803,49051284,140236449,121501075,1142097,34035514,95066637,74703676,41388901],#[172,173,0,174,175,51732838,176,177,31002782,178,31002784,179,45427553,42424723,180,42424724,55065846,42424722,182,42424728,55065844,42424730,55065842,0,0,169925148,31002786,55065843,31002783,31002788,131151558,42424732,42424727,55065848,42424725,8922431,42424726,199,20185072,20185057,39012326,169925153,20185063,39012324,6349203,45427554,45427579,6349192,39012327,8507915,6480804,20185052,169925147,45427556,24273587,20185055,6480806,23196823,54802209,39012325,169925149,21594593,55920341,21273577,55065869,23196812,55920339,51732837,54802212,54802211,21594585,21594582,51732843,169925174,169925151,21594587,21594602,6349195,29384865,1145372,4298369,11319241,55920340,55920342,14998616,14998614,45427552,40888322,2537503,131151559,21273572,23196817,131151584,42424749,40888337,40888317,8507917,40888320,8507916,131151561,8507914,40888328,90558400,45427558,73703516,11947384,6480805,21273575,10764640,6480807,3088587,33267054,20954003,14998624,21211325,21211324,16441058,131151565,29166315,29091586,39044049,15082038,131151557,152557509,16351282,51732864,16351262,6349197,51732841,16351267,16351265,39044051,15082040,13175953,152557511,51732839,131151563,31002809,24273582,152557512,15678013,8336844,18336569,45427560,6480814,18336570,850458,6349212,40088399,39044052,8728131,41390780,13175955,23196815,1336441,12207540,47459420,8507924,2537505,14998617,16784166,23196832,24273585,366361,16853255,3022566,21615765,3147353],#[189,190,13739230,191,15858224,42403355,13739231,192,31002799,68802787,58706,3116525,22546090,0,0,33379589,4118567,28990731,16034944,3116526,28990729,193,33040721,28990732,13739229,33040720,15858226,0,31002800,13739232,26162740,58707,3116524,4118566,33690262,3116528,3116527,99405894,18181694,73329139,2298044,22893204,108618384,68812892,17114319,29386254,26162742,28074258,4860955,39342504,22546089,8830108,93312129,151808094,33926689,65838990,42968554,26162739,92596554,40702449,23634629,44392162,492073,71053144,55065879,2973199,2808224,22184444,90933465,6497263,14164135,44156244,68015789,83967119,17992749,22546092,43926649,73582255,18181695,6108103,25139582,39342505,4740873,29739245,8609208,35439149,85283119,42403357,44392159,189141134,4860954,33040719,64156384,42424759,17982884,13147289,72654695,244958340,3514878,4766009,52878029,115635702,8246364,13042474,10285233,22546093,4091807,4091808,26209538,22140043,926357,61483503,2973200,2511428,7464300,12623725,13147290,20522772,21997405,96828455,42403354,173263359,44182324,47837262,1307519,99405897,20522768,3661274,1730044,3056149,40702450,1361569,90933464,29338079,8903424,47973814,9137949,115366154,4104963,30703200,20617720,9070513,2298045,492077,14390913,1361570,438975,6108107,26162743,31479883,25139583,10857458,6601372,6601373,102272935,103567785,1307520,10857457,17474818,19172940,17982885,9615478,9970810,18341745,104998230,2680640,12291435,253799],#[226,227,228,229,206322,3737667,54574981,36332636,324294,37147146,36332638,29133,7996806,37147149,266951,29131,4499302,11896869,1543472,30719426,4499304,29111324,29134,21480636,50975956,28653306,8414637,139944136,4499301,45628531,6677989,15353013,10397566,2039322,25740248,0,4499303,28934131,18778607,0,50975959,266952,2071751,7153629,83693129,96279494,3737666,80880411,9127156,10057051,4286156,120412581,19793338,14941527,3737669,15856146,112969899,0,20401751,1543471,138686651,12933689,7092526,61675741,18778606,11972771,3061808,7996809,3061807,324292,29111321,19793339,7092527,13340236,2039321,15353014,206321,12529487,324291,3618051,324293,18099926,29132,19793336,37917476,11896866,96279491,19481259,266954,2123924,21480639,61213731,37147148,42387179,109116604,25740246,266953,105562226,3061809,30687936,13340239,13933144,30687939,7996808,33207138,12933688,63511561,19481258,14941529,33207136,45628534,13340238,11972774,2123923,109481089,18251034,49355163,37460874,63511564,12669314,10397568,28670931,7092529,12933686,71974149,21480638,9127159,28934134,3061806,2071754,1543473,30719429,14941526,4286159,36332639,77380089,71163631,46371604,10397569,206323,7539969,4286158,3618054,8414636,2071753,18099929,9127158,83693126,18099928,3618053,206324,1543474,23328209,89380361,64775629,119597601,12529489,20401753,2039324,37460871,27436479,74214401,8414638,2123921,102462814,20401754,2039323,15856149]]

private def fourth (i : Fin 20) (h : H) : Fin 235 × List Sym :=
  let code := (fourthCodes[i.val]!)[h.val]!
  (Fin.ofNat 235 code,decode 7 (code/235))

private def fourthTest (i : Fin 20) (j : Nat) : Bool :=
  let h := Fin.ofNat 168 j
  let q := fourth i h
  decide (h ∈ tripleMarks i) ||
    (((h :: tripleMarks i).map (travel q.2)).toFinset == (quadMarks q.1).toFinset)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route0At0 : ValidOn (fourthTest 0) 0 24 := scanned _ 0 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route0At24 : ValidOn (fourthTest 0) 24 48 := scanned _ 24 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route0At48 : ValidOn (fourthTest 0) 48 72 := scanned _ 48 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route0At72 : ValidOn (fourthTest 0) 72 96 := scanned _ 72 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route0At96 : ValidOn (fourthTest 0) 96 120 := scanned _ 96 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route0At120 : ValidOn (fourthTest 0) 120 144 := scanned _ 120 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route0At144 : ValidOn (fourthTest 0) 144 168 := scanned _ 144 24 (by decide +kernel)
private theorem routeAll0 : ValidOn (fourthTest 0) 0 168 := (combine (combine route0At0 (combine route0At24 route0At48)) (combine (combine route0At72 route0At96) (combine route0At120 route0At144)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route1At0 : ValidOn (fourthTest 1) 0 24 := scanned _ 0 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route1At24 : ValidOn (fourthTest 1) 24 48 := scanned _ 24 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route1At48 : ValidOn (fourthTest 1) 48 72 := scanned _ 48 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route1At72 : ValidOn (fourthTest 1) 72 96 := scanned _ 72 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route1At96 : ValidOn (fourthTest 1) 96 120 := scanned _ 96 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route1At120 : ValidOn (fourthTest 1) 120 144 := scanned _ 120 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route1At144 : ValidOn (fourthTest 1) 144 168 := scanned _ 144 24 (by decide +kernel)
private theorem routeAll1 : ValidOn (fourthTest 1) 0 168 := (combine (combine route1At0 (combine route1At24 route1At48)) (combine (combine route1At72 route1At96) (combine route1At120 route1At144)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route2At0 : ValidOn (fourthTest 2) 0 24 := scanned _ 0 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route2At24 : ValidOn (fourthTest 2) 24 48 := scanned _ 24 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route2At48 : ValidOn (fourthTest 2) 48 72 := scanned _ 48 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route2At72 : ValidOn (fourthTest 2) 72 96 := scanned _ 72 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route2At96 : ValidOn (fourthTest 2) 96 120 := scanned _ 96 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route2At120 : ValidOn (fourthTest 2) 120 144 := scanned _ 120 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route2At144 : ValidOn (fourthTest 2) 144 168 := scanned _ 144 24 (by decide +kernel)
private theorem routeAll2 : ValidOn (fourthTest 2) 0 168 := (combine (combine route2At0 (combine route2At24 route2At48)) (combine (combine route2At72 route2At96) (combine route2At120 route2At144)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route3At0 : ValidOn (fourthTest 3) 0 24 := scanned _ 0 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route3At24 : ValidOn (fourthTest 3) 24 48 := scanned _ 24 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route3At48 : ValidOn (fourthTest 3) 48 72 := scanned _ 48 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route3At72 : ValidOn (fourthTest 3) 72 96 := scanned _ 72 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route3At96 : ValidOn (fourthTest 3) 96 120 := scanned _ 96 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route3At120 : ValidOn (fourthTest 3) 120 144 := scanned _ 120 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route3At144 : ValidOn (fourthTest 3) 144 168 := scanned _ 144 24 (by decide +kernel)
private theorem routeAll3 : ValidOn (fourthTest 3) 0 168 := (combine (combine route3At0 (combine route3At24 route3At48)) (combine (combine route3At72 route3At96) (combine route3At120 route3At144)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route4At0 : ValidOn (fourthTest 4) 0 24 := scanned _ 0 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route4At24 : ValidOn (fourthTest 4) 24 48 := scanned _ 24 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route4At48 : ValidOn (fourthTest 4) 48 72 := scanned _ 48 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route4At72 : ValidOn (fourthTest 4) 72 96 := scanned _ 72 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route4At96 : ValidOn (fourthTest 4) 96 120 := scanned _ 96 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route4At120 : ValidOn (fourthTest 4) 120 144 := scanned _ 120 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route4At144 : ValidOn (fourthTest 4) 144 168 := scanned _ 144 24 (by decide +kernel)
private theorem routeAll4 : ValidOn (fourthTest 4) 0 168 := (combine (combine route4At0 (combine route4At24 route4At48)) (combine (combine route4At72 route4At96) (combine route4At120 route4At144)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route5At0 : ValidOn (fourthTest 5) 0 24 := scanned _ 0 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route5At24 : ValidOn (fourthTest 5) 24 48 := scanned _ 24 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route5At48 : ValidOn (fourthTest 5) 48 72 := scanned _ 48 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route5At72 : ValidOn (fourthTest 5) 72 96 := scanned _ 72 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route5At96 : ValidOn (fourthTest 5) 96 120 := scanned _ 96 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route5At120 : ValidOn (fourthTest 5) 120 144 := scanned _ 120 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route5At144 : ValidOn (fourthTest 5) 144 168 := scanned _ 144 24 (by decide +kernel)
private theorem routeAll5 : ValidOn (fourthTest 5) 0 168 := (combine (combine route5At0 (combine route5At24 route5At48)) (combine (combine route5At72 route5At96) (combine route5At120 route5At144)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route6At0 : ValidOn (fourthTest 6) 0 24 := scanned _ 0 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route6At24 : ValidOn (fourthTest 6) 24 48 := scanned _ 24 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route6At48 : ValidOn (fourthTest 6) 48 72 := scanned _ 48 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route6At72 : ValidOn (fourthTest 6) 72 96 := scanned _ 72 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route6At96 : ValidOn (fourthTest 6) 96 120 := scanned _ 96 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route6At120 : ValidOn (fourthTest 6) 120 144 := scanned _ 120 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route6At144 : ValidOn (fourthTest 6) 144 168 := scanned _ 144 24 (by decide +kernel)
private theorem routeAll6 : ValidOn (fourthTest 6) 0 168 := (combine (combine route6At0 (combine route6At24 route6At48)) (combine (combine route6At72 route6At96) (combine route6At120 route6At144)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route7At0 : ValidOn (fourthTest 7) 0 24 := scanned _ 0 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route7At24 : ValidOn (fourthTest 7) 24 48 := scanned _ 24 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route7At48 : ValidOn (fourthTest 7) 48 72 := scanned _ 48 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route7At72 : ValidOn (fourthTest 7) 72 96 := scanned _ 72 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route7At96 : ValidOn (fourthTest 7) 96 120 := scanned _ 96 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route7At120 : ValidOn (fourthTest 7) 120 144 := scanned _ 120 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route7At144 : ValidOn (fourthTest 7) 144 168 := scanned _ 144 24 (by decide +kernel)
private theorem routeAll7 : ValidOn (fourthTest 7) 0 168 := (combine (combine route7At0 (combine route7At24 route7At48)) (combine (combine route7At72 route7At96) (combine route7At120 route7At144)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route8At0 : ValidOn (fourthTest 8) 0 24 := scanned _ 0 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route8At24 : ValidOn (fourthTest 8) 24 48 := scanned _ 24 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route8At48 : ValidOn (fourthTest 8) 48 72 := scanned _ 48 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route8At72 : ValidOn (fourthTest 8) 72 96 := scanned _ 72 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route8At96 : ValidOn (fourthTest 8) 96 120 := scanned _ 96 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route8At120 : ValidOn (fourthTest 8) 120 144 := scanned _ 120 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route8At144 : ValidOn (fourthTest 8) 144 168 := scanned _ 144 24 (by decide +kernel)
private theorem routeAll8 : ValidOn (fourthTest 8) 0 168 := (combine (combine route8At0 (combine route8At24 route8At48)) (combine (combine route8At72 route8At96) (combine route8At120 route8At144)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route9At0 : ValidOn (fourthTest 9) 0 24 := scanned _ 0 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route9At24 : ValidOn (fourthTest 9) 24 48 := scanned _ 24 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route9At48 : ValidOn (fourthTest 9) 48 72 := scanned _ 48 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route9At72 : ValidOn (fourthTest 9) 72 96 := scanned _ 72 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route9At96 : ValidOn (fourthTest 9) 96 120 := scanned _ 96 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route9At120 : ValidOn (fourthTest 9) 120 144 := scanned _ 120 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route9At144 : ValidOn (fourthTest 9) 144 168 := scanned _ 144 24 (by decide +kernel)
private theorem routeAll9 : ValidOn (fourthTest 9) 0 168 := (combine (combine route9At0 (combine route9At24 route9At48)) (combine (combine route9At72 route9At96) (combine route9At120 route9At144)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route10At0 : ValidOn (fourthTest 10) 0 24 := scanned _ 0 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route10At24 : ValidOn (fourthTest 10) 24 48 := scanned _ 24 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route10At48 : ValidOn (fourthTest 10) 48 72 := scanned _ 48 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route10At72 : ValidOn (fourthTest 10) 72 96 := scanned _ 72 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route10At96 : ValidOn (fourthTest 10) 96 120 := scanned _ 96 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route10At120 : ValidOn (fourthTest 10) 120 144 := scanned _ 120 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route10At144 : ValidOn (fourthTest 10) 144 168 := scanned _ 144 24 (by decide +kernel)
private theorem routeAll10 : ValidOn (fourthTest 10) 0 168 := (combine (combine route10At0 (combine route10At24 route10At48)) (combine (combine route10At72 route10At96) (combine route10At120 route10At144)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route11At0 : ValidOn (fourthTest 11) 0 24 := scanned _ 0 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route11At24 : ValidOn (fourthTest 11) 24 48 := scanned _ 24 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route11At48 : ValidOn (fourthTest 11) 48 72 := scanned _ 48 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route11At72 : ValidOn (fourthTest 11) 72 96 := scanned _ 72 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route11At96 : ValidOn (fourthTest 11) 96 120 := scanned _ 96 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route11At120 : ValidOn (fourthTest 11) 120 144 := scanned _ 120 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route11At144 : ValidOn (fourthTest 11) 144 168 := scanned _ 144 24 (by decide +kernel)
private theorem routeAll11 : ValidOn (fourthTest 11) 0 168 := (combine (combine route11At0 (combine route11At24 route11At48)) (combine (combine route11At72 route11At96) (combine route11At120 route11At144)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route12At0 : ValidOn (fourthTest 12) 0 24 := scanned _ 0 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route12At24 : ValidOn (fourthTest 12) 24 48 := scanned _ 24 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route12At48 : ValidOn (fourthTest 12) 48 72 := scanned _ 48 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route12At72 : ValidOn (fourthTest 12) 72 96 := scanned _ 72 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route12At96 : ValidOn (fourthTest 12) 96 120 := scanned _ 96 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route12At120 : ValidOn (fourthTest 12) 120 144 := scanned _ 120 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route12At144 : ValidOn (fourthTest 12) 144 168 := scanned _ 144 24 (by decide +kernel)
private theorem routeAll12 : ValidOn (fourthTest 12) 0 168 := (combine (combine route12At0 (combine route12At24 route12At48)) (combine (combine route12At72 route12At96) (combine route12At120 route12At144)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route13At0 : ValidOn (fourthTest 13) 0 24 := scanned _ 0 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route13At24 : ValidOn (fourthTest 13) 24 48 := scanned _ 24 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route13At48 : ValidOn (fourthTest 13) 48 72 := scanned _ 48 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route13At72 : ValidOn (fourthTest 13) 72 96 := scanned _ 72 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route13At96 : ValidOn (fourthTest 13) 96 120 := scanned _ 96 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route13At120 : ValidOn (fourthTest 13) 120 144 := scanned _ 120 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route13At144 : ValidOn (fourthTest 13) 144 168 := scanned _ 144 24 (by decide +kernel)
private theorem routeAll13 : ValidOn (fourthTest 13) 0 168 := (combine (combine route13At0 (combine route13At24 route13At48)) (combine (combine route13At72 route13At96) (combine route13At120 route13At144)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route14At0 : ValidOn (fourthTest 14) 0 24 := scanned _ 0 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route14At24 : ValidOn (fourthTest 14) 24 48 := scanned _ 24 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route14At48 : ValidOn (fourthTest 14) 48 72 := scanned _ 48 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route14At72 : ValidOn (fourthTest 14) 72 96 := scanned _ 72 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route14At96 : ValidOn (fourthTest 14) 96 120 := scanned _ 96 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route14At120 : ValidOn (fourthTest 14) 120 144 := scanned _ 120 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route14At144 : ValidOn (fourthTest 14) 144 168 := scanned _ 144 24 (by decide +kernel)
private theorem routeAll14 : ValidOn (fourthTest 14) 0 168 := (combine (combine route14At0 (combine route14At24 route14At48)) (combine (combine route14At72 route14At96) (combine route14At120 route14At144)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route15At0 : ValidOn (fourthTest 15) 0 24 := scanned _ 0 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route15At24 : ValidOn (fourthTest 15) 24 48 := scanned _ 24 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route15At48 : ValidOn (fourthTest 15) 48 72 := scanned _ 48 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route15At72 : ValidOn (fourthTest 15) 72 96 := scanned _ 72 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route15At96 : ValidOn (fourthTest 15) 96 120 := scanned _ 96 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route15At120 : ValidOn (fourthTest 15) 120 144 := scanned _ 120 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route15At144 : ValidOn (fourthTest 15) 144 168 := scanned _ 144 24 (by decide +kernel)
private theorem routeAll15 : ValidOn (fourthTest 15) 0 168 := (combine (combine route15At0 (combine route15At24 route15At48)) (combine (combine route15At72 route15At96) (combine route15At120 route15At144)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route16At0 : ValidOn (fourthTest 16) 0 24 := scanned _ 0 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route16At24 : ValidOn (fourthTest 16) 24 48 := scanned _ 24 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route16At48 : ValidOn (fourthTest 16) 48 72 := scanned _ 48 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route16At72 : ValidOn (fourthTest 16) 72 96 := scanned _ 72 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route16At96 : ValidOn (fourthTest 16) 96 120 := scanned _ 96 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route16At120 : ValidOn (fourthTest 16) 120 144 := scanned _ 120 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route16At144 : ValidOn (fourthTest 16) 144 168 := scanned _ 144 24 (by decide +kernel)
private theorem routeAll16 : ValidOn (fourthTest 16) 0 168 := (combine (combine route16At0 (combine route16At24 route16At48)) (combine (combine route16At72 route16At96) (combine route16At120 route16At144)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route17At0 : ValidOn (fourthTest 17) 0 24 := scanned _ 0 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route17At24 : ValidOn (fourthTest 17) 24 48 := scanned _ 24 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route17At48 : ValidOn (fourthTest 17) 48 72 := scanned _ 48 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route17At72 : ValidOn (fourthTest 17) 72 96 := scanned _ 72 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route17At96 : ValidOn (fourthTest 17) 96 120 := scanned _ 96 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route17At120 : ValidOn (fourthTest 17) 120 144 := scanned _ 120 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route17At144 : ValidOn (fourthTest 17) 144 168 := scanned _ 144 24 (by decide +kernel)
private theorem routeAll17 : ValidOn (fourthTest 17) 0 168 := (combine (combine route17At0 (combine route17At24 route17At48)) (combine (combine route17At72 route17At96) (combine route17At120 route17At144)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route18At0 : ValidOn (fourthTest 18) 0 24 := scanned _ 0 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route18At24 : ValidOn (fourthTest 18) 24 48 := scanned _ 24 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route18At48 : ValidOn (fourthTest 18) 48 72 := scanned _ 48 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route18At72 : ValidOn (fourthTest 18) 72 96 := scanned _ 72 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route18At96 : ValidOn (fourthTest 18) 96 120 := scanned _ 96 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route18At120 : ValidOn (fourthTest 18) 120 144 := scanned _ 120 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route18At144 : ValidOn (fourthTest 18) 144 168 := scanned _ 144 24 (by decide +kernel)
private theorem routeAll18 : ValidOn (fourthTest 18) 0 168 := (combine (combine route18At0 (combine route18At24 route18At48)) (combine (combine route18At72 route18At96) (combine route18At120 route18At144)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route19At0 : ValidOn (fourthTest 19) 0 24 := scanned _ 0 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route19At24 : ValidOn (fourthTest 19) 24 48 := scanned _ 24 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route19At48 : ValidOn (fourthTest 19) 48 72 := scanned _ 48 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route19At72 : ValidOn (fourthTest 19) 72 96 := scanned _ 72 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route19At96 : ValidOn (fourthTest 19) 96 120 := scanned _ 96 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route19At120 : ValidOn (fourthTest 19) 120 144 := scanned _ 120 24 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem route19At144 : ValidOn (fourthTest 19) 144 168 := scanned _ 144 24 (by decide +kernel)
private theorem routeAll19 : ValidOn (fourthTest 19) 0 168 := (combine (combine route19At0 (combine route19At24 route19At48)) (combine (combine route19At72 route19At96) (combine route19At120 route19At144)))


private theorem fourthTable (i : Fin 20) (h : H) (fresh : h ∉ tripleMarks i) :
    ((h :: tripleMarks i).map (travel (fourth i h).2)).toFinset = (quadMarks (fourth i h).1).toFinset := by
  have test : ValidOn (fourthTest i) 0 168 := by
    fin_cases i
    · exact routeAll0
    · exact routeAll1
    · exact routeAll2
    · exact routeAll3
    · exact routeAll4
    · exact routeAll5
    · exact routeAll6
    · exact routeAll7
    · exact routeAll8
    · exact routeAll9
    · exact routeAll10
    · exact routeAll11
    · exact routeAll12
    · exact routeAll13
    · exact routeAll14
    · exact routeAll15
    · exact routeAll16
    · exact routeAll17
    · exact routeAll18
    · exact routeAll19

  simpa [fourthTest,Fin.ofNat_val_eq_self,fresh] using test h.val (by omega) h.isLt

private theorem placeFour (a b c d : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (fresh : d ∉ [a,b,c]) :
    ∃ w : List Sym, ∃ k : Fin 235, ([a,b,c,d].map (travel w)).toFinset = (quadMarks k).toFinset := by
  obtain ⟨w,i,e⟩ := placeThree a b c ab ac bc
  let z := travel w d
  have outside : z ∉ tripleMarks i := by
    intro hz
    have h := List.mem_toFinset.mp (e.symm ▸ List.mem_toFinset.mpr hz)
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
    exact fresh (injTravel w eq ▸ hx)
  have push (x y t v : H) : [x,y,t,v].toFinset = insert v [x,y,t].toFinset := by
    ext j
    simp [or_comm,or_left_comm]
  have mid : ([a,b,c,d].map (travel w)).toFinset = (z :: tripleMarks i).toFinset := by
    change [travel w a,travel w b,travel w c,z].toFinset = _
    rw [push,show (z :: tripleMarks i).toFinset = insert z (tripleMarks i).toFinset from List.toFinset_cons]
    exact congrArg (insert z) e
  refine ⟨w++(fourth i z).2,(fourth i z).1,?_⟩
  rw [mapTravel]
  exact (mapRespect _ mid).trans (fourthTable i z outside)

/-- Transport the four marked maxima, retaining every further maximum and the exceptional budget. -/
theorem normalizeCover {n : Nat} (a b c d : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (fresh : d ∉ [a,b,c]) (R : List H) (T : Finset Box) (ct : T.card ≤ n) (ok : family T)
    (ex : ∀ r ∈ T, ∀ h : H, ¬fits r (oval h)) (cv : covered ([a,b,c,d] ++ R) T) :
    ∃ k : Fin 235, ∃ Q : List H, Q.length = R.length ∧ ∃ U : Finset Box, U.card ≤ n ∧ family U ∧
      (∀ r ∈ U, ∀ h : H, ¬fits r (oval h)) ∧ covered (quadMarks k ++ Q) U := by
  obtain ⟨w,k,e⟩ := placeFour a b c d ab ac bc fresh
  refine ⟨k,R.map (travel w),List.length_map _,?_⟩
  have moved := follow w ([a,b,c,d] ++ R) (show Possible n _ from ⟨T,ct,ok,ex,cv⟩)
  apply replaceMarks _ moved
  rw [List.map_append]
  ext j
  simp only [List.mem_toFinset,List.mem_append]
  have eq : j ∈ [a,b,c,d].map (travel w) ↔ j ∈ quadMarks k := by
    rw [←List.mem_toFinset, e, List.mem_toFinset]
  rw [eq]

#print axioms normalizeCover
end Checkpoint142.QuadSymmetry
