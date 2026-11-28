import TripleWeights

namespace Checkpoint141.TripleSymmetry
open Finset PEqualNP.Outside.L_meta_9338
open Checkpoint141.Triples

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

private def Possible (S : List H) := ∃ T : Finset Box, T.card ≤ 10 ∧ family T ∧
  (∀ b ∈ T, ∀ h : H, ¬fits b (oval h)) ∧ covered S T

private theorem replaceMarks {S Q : List H} (e : S.toFinset = Q.toFinset) (h : Possible S) : Possible Q := by
  obtain ⟨T,ct,ok,ex,cv⟩ := h
  refine ⟨T,ct,ok,ex,?_⟩
  intro p q z
  rcases cv p q z with ⟨i,hi,t⟩|yes
  · exact Or.inl ⟨i,List.mem_toFinset.mp (e ▸ List.mem_toFinset.mpr hi),t⟩
  · exact Or.inr yes

private theorem step (g : Sym) (S : List H) (h : Possible S) : Possible (S.map (labelAt g)) := by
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

private theorem follow (w : List Sym) (S : List H) (h : Possible S) : Possible (S.map (travel w)) := by
  induction w generalizing S with
  | nil =>
    change Possible (S.map (fun x => x))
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
      (markedIds (Fin.castLE (by decide) (third v h).1)).toFinset)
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
      (markedIds (Fin.castLE (by decide) (third i z).1)).toFinset := by
  simpa [thirdRouteTest,Fin.ofNat_val_eq_self,a,b] using thirdRouteChecked i z

private theorem appendThird (a b c : H) : [a,b,c].toFinset = insert c [a,b].toFinset := by
  ext x
  simp [or_comm,or_left_comm]

/-- Every distinct triple transports to one of the twenty fixed roots, preserving the exceptional budget. -/
theorem normalize (a b c : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (T : Finset Box) (ct : T.card ≤ 10) (ok : family T) (ex : ∀ b ∈ T, ∀ h : H, ¬fits b (oval h))
    (cv : covered [a,b,c] T) :
    ∃ i : Fin 20, ∃ U : Finset Box, U.card ≤ 10 ∧ family U ∧
      (∀ t ∈ U, ∀ h : H, ¬fits t (oval h)) ∧ covered (markedIds (Fin.castLE (by decide) i)) U := by
  let u := (firstMoves[a.val]!).map liftG
  have start : travel u a = 0 := (usual _ _).trans (startFacts.1 a)
  let y := travel u b
  let z := travel u c
  have yn : y ≠ 0 := fun he => ab (injTravel u (start.trans he.symm))
  have zn : z ≠ 0 := fun he => ac (injTravel u (start.trans he.symm))
  have zy : z ≠ y := fun he => bc (injTravel u he.symm)
  have first := follow u [a,b,c] ⟨T,ct,ok,ex,cv⟩
  change Possible [travel u a,y,z] at first
  rw [start] at first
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
  have mid := follow w [0,y,z] first
  change Possible [travel w 0,travel w y,t] at mid
  have mid' : Possible [(ends i).1,(ends i).2,t] :=
    replaceMarks (by rw [appendThird,pairs,←appendThird]) mid
  exact ⟨(third i t).1,replaceMarks (tripleTable i t both.1 both.2) (follow _ _ mid')⟩

#print axioms normalize
end Checkpoint141.TripleSymmetry
