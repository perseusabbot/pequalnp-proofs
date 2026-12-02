import SevenParent
import SevenChild

namespace Checkpoint143.Seven
open PEqualNP.Outside.L_meta_9338
open Checkpoint143

private def routeWords : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x400040400000000000000000400000000000000000003030000000000000000000000000303000000000000000000000202000000000000000200000000000000000000000000000200000000000101000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xc00000c00000c0b0000000000000000000000000000000b00000a0000000000000000000000000a000000000a0009000000000009000000000008000000000000000000000000000008000000000000080000000000070007000000060000000000000000000000000006000000060000000000000000000005000000000000000000000000000005000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x15000000000015001500150000001400140000000000000014130000001300130000000013000000000000000000000000000000120012001211000000001100000000100000000000000000000010000000000000000f00000f0f00000000000e0000000000000e000000000000000e00000e0000000d0d00000000000000000000000000000000000d00000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f000000000000001f001f001f001e1e1e00000000001e00000000000000000000000000000000000000000000000000001d00001d001d000000000000001d1c1c00001b000000000000000000000000001b001a1a001a00001a00190000190019000019000000000000000000000000000018000000180000171700001600000016001600000016000000000000000000000000000000000000000000000000000000000000,0x2a2a2a00002a002a00292929002928280000000000000000000000000000000000000000000000000000000000000000000000280027002726260000262600000025250000250000000024000000000024000000000000000000230023230023000000220000220000000000000000000021000000210000000000000000000020000000000020000000002000000000000000000000000000000020000000000000000000,0x0,0x0,0x2f00002f002f002f2f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e002e00002e0000000000000000000000000000002e000000000000002d00000000000000000000000000000000000000002d002d002d002c000000000000000000002c00000000002b000000002b00000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x33000000330000003300330000000033000033000032003200320000000000000000000000000000003200000000320032003131000000003100000000310000000000000031000000000000000000000000000000000031300000000000000000300000000000300000000030000000000000000000300000000000000000000000300000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x42420000000042000000000000000000410000000000410000400040400040003f0000003f003f0000000000000000003f000000003e003e0000003d003d3c000000003c3b3a0000000000000000000000003a000039390000380000380000373700000000360000000000000000360000000035000000000000000000000000000035000000000034000000340000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4e0000004e004e004e4d0000000000004d000000004c4c004b004b00000000000000000000000000000000000000004b0000004b4a004a494900480048004800000000480047470000000046000046000000000000000045004544000000440043000000000000000000000000000043000000000043000000000000000000000000000043000000000000000000000000000000000000000000000000000000000000000000,0x5600000000000056000000000000000056550000000000000000005500000000000000005400000000005400000000530000000000530000000000005200000000000000005200000000000000005200510000000051005000000000000000000000000000005000000000004f00004f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x5c000000000000005c5c005c005c5b005b000000005b5a0000005a00005a000000000000000000000000000000000000590000590000595900000000590000000000005900000000000000000000580000000058000000000000000000000000000000000000000000000000000000000058000057000000000057000000000000000000000000000000000000000000000000005700000000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x6000000060600000000000006000000000000000005f0000005f5f00000000000000000000000000000000000000005f0000005e0000005e00005e00000000000000005e000000000000000000000000000000005d005d5d00005d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x82008200810080008080007f007f7f7e007e007d7d007d7c00007c7c7b00007b7b7a007a79007900790078780000007776000076007676007675000075747373727272710000007170700000706f6f0000006f006e6e00006e6e006e0000006d6d00006d006d6d006c006c6b6a6a00690069000000696868006867000000676766660000006565000000650064000000640000006300000000006300006261000000000061000000,0x8600860000000000008686000086008600008500000000000000000085000000000000850000000000000000000000000000000000000000850085840000848400000000000000000000000000000000000000008400000000000000000000000000000000008400008300000000830000000000000083000000000000000000000083000000000000000000000000008300000000000000000000000000000000000000,0x0,0x0,0x8d008d000000000000008d008c008c0000000000000000000000000000008b000000008b00000000008b000000008a008a000000890000008900000000000000890000000000000000000000880000000088000087000000000000000000000000000000000000000000000000000000008700000000000000870000000087000000000087000000000000000000000000000000000000000000000000000000,0x0,0x9200009200000092000000009200000000000000000000009200009100000000000000000000009100000000000000000091000000910000000000900000000090000000000000000000000090000000008f008f0000000000000000000000008e00008e0000008e000000000000000000000000000000008e000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x960096009600000000000000000000960000000000000000000000000000000000000000000095000000950000000095000000000000000000950000000000000000949400000000000000009400000000000000000094000000000000000000930000000000000000000093000000930000000000000000000093000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0xa000a000a00000000000a000009f009f00009f009f00009e00009e000000009d0000000000009d00000000000000009c9c00000000009c009c9b0000009b00009b009b9a000000009a0000009a000000000000000000009a0000000000000099000000000000000099000000009800980000000000970000009700000000970097000000000000000000000000000000000000000000000000000000000000000000000000000000,0xa700a7000000a7a70000a700a700000000000000000000a6000000000000a6000000a60000000000000000000000000000a5a500a5a40000a400a40000000000000000000000000000000000a30000a300000000000000a300000000000000000000a20000a20000000000000000000000a200000000a10000000000000000000000a100000000000000000000000000000000000000a1000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xb5b500000000000000000000b40000b4b300b3b3b2000000000000000000000000000000000000000000000000000000000000000000000000b200b100000000b10000000000000000b000b0000000b000af00000000af000000ae0000aead0000ad000000000000000000000000acab000000ab0000000000000000aa0000000000000000aa0000000000000000000000a90000000000000000a900000000a80000000000000000,0x0,0x0,0x0,0x0,0xbdbd00000000bdbd00bc00bcbc00bc00000000bb0000000000000000bb000000bb00bb000000000000000000000000000000ba000000ba00ba0000b90000000000000000000000000000000000b900000000b9b90000b80000b8b800b80000b70000000000b700000000000000b7b70000000000000000000000000000000000000000000000b600000000000000000000000000b6000000000000000000000000000000b60000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xc8c8000000c800c8000000c800c7c7c600000000c60000c5000000c500000000c500c500c400000000000000000000c4c400c400000000c300c300000000000000c300c2000000c2c100000000c1000000000000000000000000c1000000c1000000c000000000000000000000c000000000000000000000c000c0000000000000000000000000bf00000000000000bf00000000be000000be00000000000000000000000000,0x0,0xd3d3000000d3000000d300d30000d2d200000000d2000000000000d2d10000d10000d100d000d0cf00cf00000000cfcfce0000ce00ce00cd00cd000000000000000000cc000000cccc0000cc0000cb0000000000000000000000cb000000cb0000000000000000000000000000ca00ca00000000000000000000000000c9000000000000000000c90000000000000000c900000000000000c900000000000000000000000000,0xf200f2f1000000f000f000ef00ee00eeedec00000000eb00000000ea00e9e900e8e7e70000000000e7e6000000e60000e5e4e400e3e200e200e100000000000000e0e0e000df000000dedd0000dcdcdcdb0000000000000000000000da00000000000000d900000000000000000000d800d80000000000000000d7d6d6000000000000000000000000d5000000000000000000d4000000000000d400000000000000000000000000,0x0,0x0,0x0,0x0,0x0]
private def code (k : Fin 235) (h : H) : Nat :=
  (routeWords[k.val]! >>> (8*h.val)) % (2^8)

private def passes (k : Fin 235) (h : H) : Bool :=
  let j := code k h
  if j = 0 then
    decide (6*Parent.tLim k + 3*Parent.charge k h < Parent.mass k)
  else
    let i : Child.tK := Fin.ofNat _ (j-1)
    decide (Child.owner i = k ∧ 6*Child.tLim i + Child.charge i h + 2*Child.top i < Child.mass i)

private def routeTest (n : Nat) : Bool :=
  (List.finRange 168).all (passes (Fin.ofNat 235 n))

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt0 : ValidOn routeTest 0 4 :=
  scanned _ 0 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt4 : ValidOn routeTest 4 8 :=
  scanned _ 4 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt8 : ValidOn routeTest 8 12 :=
  scanned _ 8 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt12 : ValidOn routeTest 12 16 :=
  scanned _ 12 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt16 : ValidOn routeTest 16 20 :=
  scanned _ 16 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt20 : ValidOn routeTest 20 24 :=
  scanned _ 20 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt24 : ValidOn routeTest 24 28 :=
  scanned _ 24 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt28 : ValidOn routeTest 28 32 :=
  scanned _ 28 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt32 : ValidOn routeTest 32 36 :=
  scanned _ 32 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt36 : ValidOn routeTest 36 40 :=
  scanned _ 36 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt40 : ValidOn routeTest 40 44 :=
  scanned _ 40 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt44 : ValidOn routeTest 44 48 :=
  scanned _ 44 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt48 : ValidOn routeTest 48 52 :=
  scanned _ 48 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt52 : ValidOn routeTest 52 56 :=
  scanned _ 52 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt56 : ValidOn routeTest 56 60 :=
  scanned _ 56 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt60 : ValidOn routeTest 60 64 :=
  scanned _ 60 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt64 : ValidOn routeTest 64 68 :=
  scanned _ 64 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt68 : ValidOn routeTest 68 72 :=
  scanned _ 68 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt72 : ValidOn routeTest 72 76 :=
  scanned _ 72 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt76 : ValidOn routeTest 76 80 :=
  scanned _ 76 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt80 : ValidOn routeTest 80 84 :=
  scanned _ 80 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt84 : ValidOn routeTest 84 88 :=
  scanned _ 84 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt88 : ValidOn routeTest 88 92 :=
  scanned _ 88 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt92 : ValidOn routeTest 92 96 :=
  scanned _ 92 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt96 : ValidOn routeTest 96 100 :=
  scanned _ 96 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt100 : ValidOn routeTest 100 104 :=
  scanned _ 100 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt104 : ValidOn routeTest 104 108 :=
  scanned _ 104 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt108 : ValidOn routeTest 108 112 :=
  scanned _ 108 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt112 : ValidOn routeTest 112 116 :=
  scanned _ 112 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt116 : ValidOn routeTest 116 120 :=
  scanned _ 116 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt120 : ValidOn routeTest 120 124 :=
  scanned _ 120 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt124 : ValidOn routeTest 124 128 :=
  scanned _ 124 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt128 : ValidOn routeTest 128 132 :=
  scanned _ 128 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt132 : ValidOn routeTest 132 136 :=
  scanned _ 132 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt136 : ValidOn routeTest 136 140 :=
  scanned _ 136 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt140 : ValidOn routeTest 140 144 :=
  scanned _ 140 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt144 : ValidOn routeTest 144 148 :=
  scanned _ 144 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt148 : ValidOn routeTest 148 152 :=
  scanned _ 148 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt152 : ValidOn routeTest 152 156 :=
  scanned _ 152 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt156 : ValidOn routeTest 156 160 :=
  scanned _ 156 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt160 : ValidOn routeTest 160 164 :=
  scanned _ 160 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt164 : ValidOn routeTest 164 168 :=
  scanned _ 164 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt168 : ValidOn routeTest 168 172 :=
  scanned _ 168 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt172 : ValidOn routeTest 172 176 :=
  scanned _ 172 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt176 : ValidOn routeTest 176 180 :=
  scanned _ 176 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt180 : ValidOn routeTest 180 184 :=
  scanned _ 180 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt184 : ValidOn routeTest 184 188 :=
  scanned _ 184 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt188 : ValidOn routeTest 188 192 :=
  scanned _ 188 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt192 : ValidOn routeTest 192 196 :=
  scanned _ 192 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt196 : ValidOn routeTest 196 200 :=
  scanned _ 196 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt200 : ValidOn routeTest 200 204 :=
  scanned _ 200 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt204 : ValidOn routeTest 204 208 :=
  scanned _ 204 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt208 : ValidOn routeTest 208 212 :=
  scanned _ 208 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt212 : ValidOn routeTest 212 216 :=
  scanned _ 212 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt216 : ValidOn routeTest 216 220 :=
  scanned _ 216 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt220 : ValidOn routeTest 220 224 :=
  scanned _ 220 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt224 : ValidOn routeTest 224 228 :=
  scanned _ 224 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt228 : ValidOn routeTest 228 232 :=
  scanned _ 228 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem allRoutesAt232 : ValidOn routeTest 232 235 :=
  scanned _ 232 3 (by decide +kernel)

private theorem allRoutes : ValidOn routeTest 0 235 := (combine (combine (combine (combine (combine allRoutesAt0 (combine allRoutesAt4 allRoutesAt8)) (combine (combine allRoutesAt12 allRoutesAt16) (combine allRoutesAt20 allRoutesAt24))) (combine (combine allRoutesAt28 (combine allRoutesAt32 allRoutesAt36)) (combine (combine allRoutesAt40 allRoutesAt44) (combine allRoutesAt48 allRoutesAt52)))) (combine (combine (combine allRoutesAt56 (combine allRoutesAt60 allRoutesAt64)) (combine (combine allRoutesAt68 allRoutesAt72) (combine allRoutesAt76 allRoutesAt80))) (combine (combine (combine allRoutesAt84 allRoutesAt88) (combine allRoutesAt92 allRoutesAt96)) (combine (combine allRoutesAt100 allRoutesAt104) (combine allRoutesAt108 allRoutesAt112))))) (combine (combine (combine (combine allRoutesAt116 (combine allRoutesAt120 allRoutesAt124)) (combine (combine allRoutesAt128 allRoutesAt132) (combine allRoutesAt136 allRoutesAt140))) (combine (combine (combine allRoutesAt144 allRoutesAt148) (combine allRoutesAt152 allRoutesAt156)) (combine (combine allRoutesAt160 allRoutesAt164) (combine allRoutesAt168 allRoutesAt172)))) (combine (combine (combine allRoutesAt176 (combine allRoutesAt180 allRoutesAt184)) (combine (combine allRoutesAt188 allRoutesAt192) (combine allRoutesAt196 allRoutesAt200))) (combine (combine (combine allRoutesAt204 allRoutesAt208) (combine allRoutesAt212 allRoutesAt216)) (combine (combine allRoutesAt220 allRoutesAt224) (combine allRoutesAt228 allRoutesAt232))))))

private theorem routePasses (k : Fin 235) (h : H) : passes k h = true := by
  have all := allRoutes k.val (by omega) k.isLt
  simp only [routeTest, Fin.ofNat_val_eq_self, List.all_eq_true] at all
  exact all h (List.mem_finRange h)

/-- If the initial weight needs a marked maximum, the selected weight belongs to the
    same quartet and leaves too much mass for it, two further maxima and six exceptions. -/
theorem refinement (k : Fin 235) (h : H) :
    6*Parent.tLim k + 3*Parent.charge k h < Parent.mass k ∨
    ∃ i : Child.tK, Child.owner i = k ∧
      6*Child.tLim i + Child.charge i h + 2*Child.top i < Child.mass i := by
  have t := routePasses k h
  unfold passes at t
  by_cases zero : code k h = 0
  · left; simpa [zero] using t
  · right
    exact ⟨Fin.ofNat _ (code k h-1), by simpa [zero] using t⟩

#print axioms refinement
end Checkpoint143.Seven
