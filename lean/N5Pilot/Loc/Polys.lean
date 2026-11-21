/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import N5Pilot.Common.G
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace N5Pilot.Loc
open N5Pilot
/-- an integer pair (a,b) means (a + b*sqrt3)/DELTA; multiplier polynomials are scaled by d -/
def d : Nat := 1797408000000000000000
def DELTA : Nat := 2072270335752383609438208000000000000000
def D : Nat := 30
/-- local box |y_i| <= b_i = RLOC/RHO_i, multiplier polynomial d - c_i y_i^2 with c_i = d/b_i^2 -/
def B1_0 : List Nat := [0, 1, 8, 64, 512, 4096, 32768]
def B2_0 : List Nat := [1, 8, 64, 512, 4096, 32768, 2, 9, 65, 513, 4097, 32769, 16, 72, 520, 4104, 32776, 128, 576, 4160, 32832, 1024, 4608, 33280, 8192, 36864, 65536]
def B3_0 : List Nat := [1, 8, 64, 512, 4096, 32768, 2, 9, 65, 513, 4097, 32769, 16, 72, 520, 4104, 32776, 128, 576, 4160, 32832, 1024, 4608, 33280, 8192, 36864, 65536, 3, 10, 66, 514, 4098, 32770, 17, 73, 521, 4105, 32777, 129, 577, 4161, 32833, 1025, 4609, 33281, 8193, 36865, 65537, 24, 80, 528, 4112, 32784, 136, 584, 4168, 32840, 1032, 4616, 33288, 8200, 36872, 65544, 192, 640, 4224, 32896, 1088, 4672, 33344, 8256, 36928, 65600, 1536, 5120, 33792, 8704, 37376, 66048, 12288, 40960, 69632, 98304]
def B1_1 : List Nat := [0, 1, 8, 64, 262144, 2097152, 16777216]
def B2_1 : List Nat := [1, 8, 64, 262144, 2097152, 16777216, 2, 9, 65, 262145, 2097153, 16777217, 16, 72, 262152, 2097160, 16777224, 128, 262208, 2097216, 16777280, 524288, 2359296, 17039360, 4194304, 18874368, 33554432]
def B3_1 : List Nat := [1, 8, 64, 262144, 2097152, 16777216, 2, 9, 65, 262145, 2097153, 16777217, 16, 72, 262152, 2097160, 16777224, 128, 262208, 2097216, 16777280, 524288, 2359296, 17039360, 4194304, 18874368, 33554432, 3, 10, 66, 262146, 2097154, 16777218, 17, 73, 262153, 2097161, 16777225, 129, 262209, 2097217, 16777281, 524289, 2359297, 17039361, 4194305, 18874369, 33554433, 24, 80, 262160, 2097168, 16777232, 136, 262216, 2097224, 16777288, 524296, 2359304, 17039368, 4194312, 18874376, 33554440, 192, 262272, 2097280, 16777344, 524352, 2359360, 17039424, 4194368, 18874432, 33554496, 786432, 2621440, 17301504, 4456448, 19136512, 33816576, 6291456, 20971520, 35651584, 50331648]
def B1_2 : List Nat := [0, 1, 8, 64, 134217728, 1073741824, 8589934592]
def B2_2 : List Nat := [1, 8, 64, 134217728, 1073741824, 8589934592, 2, 9, 65, 134217729, 1073741825, 8589934593, 16, 72, 134217736, 1073741832, 8589934600, 128, 134217792, 1073741888, 8589934656, 268435456, 1207959552, 8724152320, 2147483648, 9663676416, 17179869184]
def B3_2 : List Nat := [1, 8, 64, 134217728, 1073741824, 8589934592, 2, 9, 65, 134217729, 1073741825, 8589934593, 16, 72, 134217736, 1073741832, 8589934600, 128, 134217792, 1073741888, 8589934656, 268435456, 1207959552, 8724152320, 2147483648, 9663676416, 17179869184, 3, 10, 66, 134217730, 1073741826, 8589934594, 17, 73, 134217737, 1073741833, 8589934601, 129, 134217793, 1073741889, 8589934657, 268435457, 1207959553, 8724152321, 2147483649, 9663676417, 17179869185, 24, 80, 134217744, 1073741840, 8589934608, 136, 134217800, 1073741896, 8589934664, 268435464, 1207959560, 8724152328, 2147483656, 9663676424, 17179869192, 192, 134217856, 1073741952, 8589934720, 268435520, 1207959616, 8724152384, 2147483712, 9663676480, 17179869248, 402653184, 1342177280, 8858370048, 2281701376, 9797894144, 17314086912, 3221225472, 10737418240, 18253611008, 25769803776]
def gmul : Int := 56169
def g0 : Poly := scaleP gmul Common.gC0
def g1 : Poly := scaleP gmul Common.gC1
def g2 : Poly := scaleP gmul Common.gC2
def g3 : Poly := scaleP gmul Common.gC3
def g4 : Poly := scaleP gmul Common.gC4
def g5 : Poly := scaleP gmul Common.gC5
def g6 : Poly := scaleP gmul Common.gC6
def g7 : Poly := scaleP gmul Common.gC7
def g8 : Poly := scaleP gmul Common.gC8
def g9 : Poly := scaleP gmul Common.gC9
def g10 : Poly := scaleP gmul Common.gC10
def g11 : Poly := scaleP gmul Common.gC11
def gs : List Poly := [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11]
/-- d - c * y_i^2 (local box multiplier) -/
def pBoxL (d c i : Nat) : Poly := [(0, (d : Int), 0), (2 * 8 ^ i, -(c : Int), 0)]
def cB0 : Nat := 93571200000000000000000
def cB1 : Nat := 12024608000000000000000
def cB2 : Nat := 12063872000000000000000
def cB3 : Nat := 11063808000000000000000
def cB4 : Nat := 11026208000000000000000
def cB5 : Nat := 47239200000000000000000
def cB6 : Nat := 11063808000000000000000
def cB7 : Nat := 11026208000000000000000
def cB8 : Nat := 47239200000000000000000
def cB9 : Nat := 11063808000000000000000
def cB10 : Nat := 11026208000000000000000
def cB11 : Nat := 47239200000000000000000
def pBox0 : Poly := pBoxL d cB0 0
def pBox1 : Poly := pBoxL d cB1 1
def pBox2 : Poly := pBoxL d cB2 2
def pBox3 : Poly := pBoxL d cB3 3
def pBox4 : Poly := pBoxL d cB4 4
def pBox5 : Poly := pBoxL d cB5 5
def pBox6 : Poly := pBoxL d cB6 6
def pBox7 : Poly := pBoxL d cB7 7
def pBox8 : Poly := pBoxL d cB8 8
def pBox9 : Poly := pBoxL d cB9 9
def pBox10 : Poly := pBoxL d cB10 10
def pBox11 : Poly := pBoxL d cB11 11
def pOne : Poly := pOneG d
def eps : Int := 31975131280659279093631549440000000000
def CK0 : Int := 13738711
def CK1 : Int := 13738711
def CK2 : Int := 13738711
def CK3 : Int := 54571261
def CK4 : Int := 54571261
def CK5 : Int := 54571261
def CK6 : Int := 51
def CK7 : Int := 51
def CK8 : Int := 51
def CK9 : Int := 51
def CK10 : Int := 51
def CK11 : Int := 51
def sqP0 : Poly := [(2 * 8 ^ 0, eps, 0), (2 * 8 ^ 1, eps, 0), (2 * 8 ^ 2, eps, 0), (2 * 8 ^ 3, eps, 0), (2 * 8 ^ 4, eps, 0), (2 * 8 ^ 5, eps, 0)]
def cgP0 : Poly := scaleP CK0 g0 ++ scaleP CK3 g3 ++ scaleP CK6 g6 ++ scaleP CK7 g7
def epsP0 : Poly := sqP0 ++ cgP0
def sqP1 : Poly := [(2 * 8 ^ 6, eps, 0), (2 * 8 ^ 7, eps, 0), (2 * 8 ^ 8, eps, 0)]
def cgP1 : Poly := scaleP CK1 g1 ++ scaleP CK4 g4 ++ scaleP CK8 g8 ++ scaleP CK9 g9
def epsP1 : Poly := sqP1 ++ cgP1
def sqP2 : Poly := [(2 * 8 ^ 9, eps, 0), (2 * 8 ^ 10, eps, 0), (2 * 8 ^ 11, eps, 0)]
def cgP2 : Poly := scaleP CK2 g2 ++ scaleP CK5 g5 ++ scaleP CK10 g10 ++ scaleP CK11 g11
def epsP2 : Poly := sqP2 ++ cgP2
