import Pinwheel.KVisits.IsolationRules

/-!
Isolation at 5/6 + 1/108. The original KVisits/IsolationTable.agda tree
is refined using periodic frames from the 30 and 44 visit certificates
and a 19-day frame for [3,7,10,10,10,16]. Zero denotes a free slot.
Each leaf gives the actual numerator and denominator of the compression
factor. The kernel checks every phase and the resulting density bound.
-/

namespace Pinwheel.KVisits.Isolation

private def slots34 : Pattern := ⟨1, [2,0,1,0,2,1,0]⟩
private def slots347 : Pattern := ⟨1, [2,3,1,0,2,1,3,1,2,0,1,3,2,1,0]⟩
private def slots34710 : Pattern := ⟨1, [2,3,1,4,2,1,3,1,2,4,1,3,2,1,0]⟩
private def slots377 : Pattern := ⟨1, [2,0,1,3,0,1,0,2,1,0,3,1,0]⟩
private def slots35 : Pattern := ⟨1, [2,0,1,0,2,1,0,0,1,2,0,1,0]⟩
private def slots357 : Pattern := ⟨1, [2,3,1,0,2,1,0,1,3,2,1,0,2,1,0,3,1,2,0,1,2,1,3,0,1,2,0]⟩
private def slots3578 : Pattern := ⟨1, [2,3,1,4,2,1,0,1,3,2,1,4,2,1,0,3,1,2,4,1,2,1,3,0,1,2,4]⟩
private def slots35711 : Pattern := ⟨1, [2,3,1,4,2,1,0,1,3,2,1,0,2,1,4,3,1,2,0,1,2,1,3,4,1,2,0]⟩
private def slots2 : Pattern := ⟨1, [0]⟩
private def slots3 : Pattern := ⟨1, [0,0]⟩
private def slots34101313 : Pattern := ⟨0, [1,2,3,1,5,2,1,4,1,2,5,1,3,2,1,4,1,2]⟩
private def slots377811 : Pattern := ⟨0, [3,1,4,1,2,5,1,3,5,1,4,2,1]⟩
private def slots3577 : Pattern := ⟨0, [1,2,4,1,2,3,1,4,2,1,3]⟩
private def slots3571616 : Pattern := ⟨0, [1,2,3,1,2,5,1,3,2,1,4]⟩
private def slots3571113 : Pattern := ⟨1, [2,3,1,4,2,1,5,1,3,2,1,0,2,1,4,3,1,2,5,1,2,1,3,4,1,2,5]⟩
private def slots34715 : Pattern := ⟨1, [2,3,1,4,2,1,3,1,2,0]⟩
private def slots3471521 : Pattern := ⟨1, [3,2,1,4,1,2,3,1,0,2,1,3,1,2,4,1,3,2,1,5,1,2,3,1,4,2,1,3,1,2,5]⟩
private def slots341010 : Pattern := ⟨1, [3,2,1,0,1,2,4]⟩
private def slots35710 : Pattern := ⟨1, [2,4,1,3,2,1,0,4,1,2,3,1,0]⟩
private def slots35712 : Pattern := ⟨0, [1,2,3,1,2,0,1,3,2,1,4]⟩
private def slots357Alt : Pattern := ⟨0, [0,1,2,3,1,0,1,2,0,1,3,2,1]⟩
private def slots371010 : Pattern := ⟨0, [1,3,2,1,0,0,1,4,2,1,3,0,1,2,0,1,4]⟩
private def slots3710101016 : Pattern := ⟨1, [1,2,3,1,4,6,1,2,5,1,6,3,1,2,4,1,0,5]⟩
private def slots345Alt : Pattern := ⟨0, [2,1,3,1,2,0,1,3,2,1,2,3,1]⟩

private theorem at2_3_from3 (_pw : PinwheelBounds) : Branch [2,3] 3 :=
  fun ts _ _ _ nc => (nc.1 ts rfl).elim

private theorem at2_4_from4 (pw : PinwheelBounds) : Branch [2,4] 4 :=
  leaf pw .classic slots2 [2] [4] 4 5 2 (by decide +kernel)

private theorem at2_5_from6 (pw : PinwheelBounds) : Branch [2,5] 6 :=
  leaf pw .classic slots2 [2] [5] 6 7 3 (by decide +kernel)

private theorem at2_5_from5 (pw : PinwheelBounds) : Branch [2,5] 5 :=
  skip (last := 5) (by decide) (by decide +kernel) (at2_5_from6 pw)

private theorem at2_from6 (pw : PinwheelBounds) : Branch [2] 6 :=
  leaf pw .classic slots2 [2] [] 6 7 3 (by decide +kernel)

private theorem at2_from5 (pw : PinwheelBounds) : Branch [2] 5 :=
  splitNext (at2_5_from5 pw) (at2_from6 pw)

private theorem at2_from4 (pw : PinwheelBounds) : Branch [2] 4 :=
  splitNext (at2_4_from4 pw) (at2_from5 pw)

private theorem at2_from3 (pw : PinwheelBounds) : Branch [2] 3 :=
  splitNext (at2_3_from3 pw) (at2_from4 pw)

theorem at2_from2 (pw : PinwheelBounds) : Branch [2] 2 :=
  skip (last := 2) (by decide) (by decide +kernel) (at2_from3 pw)

private theorem at3_3_from5 (pw : PinwheelBounds) : Branch [3,3] 5 :=
  leaf pw .classic slots3 [3] [3] 5 7 4 (by decide +kernel)

private theorem at3_3_from3 (pw : PinwheelBounds) : Branch [3,3] 3 :=
  skip (last := 4) (by decide) (by decide +kernel) (at3_3_from5 pw)

private theorem at3_4_4_from4 (_pw : PinwheelBounds) : Branch [3,4,4] 4 :=
  fun ts _ _ _ nc => (nc.2.1 ts rfl).elim

private theorem at3_4_5_from8 (pw : PinwheelBounds) : Branch [3,4,5] 8 :=
  leaf pw .classic slots345Alt [3,4,5] [] 8 13 1 (by decide +kernel)

private theorem at3_4_5_from5 (pw : PinwheelBounds) : Branch [3,4,5] 5 :=
  skip (last := 7) (by decide) (by decide +kernel) (at3_4_5_from8 pw)

private theorem at3_4_6_from6 (pw : PinwheelBounds) : Branch [3,4,6] 6 :=
  leaf pw .classic slots34 [3,4] [6] 6 7 2 (by decide +kernel)

private theorem at3_4_7_9_from9 (_pw : PinwheelBounds) : Branch [3,4,7,9] 9 :=
  fun ts _ _ _ nc => (nc.2.2 ts rfl).elim

private theorem at3_4_7_10_from16 (pw : PinwheelBounds) : Branch [3,4,7,10] 16 :=
  leaf pw .classic slots34710 [3,4,7,10] [] 16 31 1 (by decide +kernel)

private theorem at3_4_7_10_from10 (pw : PinwheelBounds) : Branch [3,4,7,10] 10 :=
  skip (last := 15) (by decide) (by decide +kernel) (at3_4_7_10_from16 pw)

private theorem at3_4_7_11_from11 (pw : PinwheelBounds) : Branch [3,4,7,11] 11 :=
  leaf pw .classic slots34 [3,4] [7,11] 11 13 4 (by decide +kernel)

private theorem at3_4_7_12_from12 (pw : PinwheelBounds) : Branch [3,4,7,12] 12 :=
  leaf pw .classic slots347 [3,4,7] [12] 12 15 2 (by decide +kernel)

private theorem at3_4_7_13_from13 (pw : PinwheelBounds) : Branch [3,4,7,13] 13 :=
  leaf pw .classic slots347 [3,4,7] [13] 13 15 2 (by decide +kernel)

private theorem at3_4_7_14_from22 (pw : PinwheelBounds) : Branch [3,4,7,14] 22 :=
  leaf pw .classic slots34 [3,4] [7,14] 22 29 10 (by decide +kernel)

private theorem at3_4_7_14_from14 (pw : PinwheelBounds) : Branch [3,4,7,14] 14 :=
  skip (last := 21) (by decide) (by decide +kernel) (at3_4_7_14_from22 pw)

private theorem at3_4_7_15_from22 (pw : PinwheelBounds) : Branch [3,4,7,15] 22 :=
  leaf pw .classic slots34715 [3,4,7,15] [] 22 16 1 (by decide +kernel)

private theorem at3_4_7_15_21_from32 (pw : PinwheelBounds) : Branch [3,4,7,15,21] 32 :=
  leaf pw .classic slots3471521 [3,4,7,15,21] [] 32 63 1 (by decide +kernel)

private theorem at3_4_7_15_21_from21 (pw : PinwheelBounds) : Branch [3,4,7,15,21] 21 :=
  skip (last := 31) (by decide) (by decide +kernel) (at3_4_7_15_21_from32 pw)

private theorem at3_4_7_15_from21 (pw : PinwheelBounds) : Branch [3,4,7,15] 21 :=
  splitNext (at3_4_7_15_21_from21 pw) (at3_4_7_15_from22 pw)

private theorem at3_4_7_15_from16 (pw : PinwheelBounds) : Branch [3,4,7,15] 16 :=
  skip (last := 20) (by decide) (by decide +kernel) (at3_4_7_15_from21 pw)

private theorem at3_4_7_15_from15 (pw : PinwheelBounds) : Branch [3,4,7,15] 15 :=
  skip (last := 15) (by decide) (by decide +kernel) (at3_4_7_15_from16 pw)

private theorem at3_4_7_from16 (pw : PinwheelBounds) : Branch [3,4,7] 16 :=
  leaf pw .classic slots347 [3,4,7] [] 16 7 1 (by decide +kernel)

private theorem at3_4_7_from15 (pw : PinwheelBounds) : Branch [3,4,7] 15 :=
  splitNext (at3_4_7_15_from15 pw) (at3_4_7_from16 pw)

private theorem at3_4_7_from14 (pw : PinwheelBounds) : Branch [3,4,7] 14 :=
  splitNext (at3_4_7_14_from14 pw) (at3_4_7_from15 pw)

private theorem at3_4_7_from13 (pw : PinwheelBounds) : Branch [3,4,7] 13 :=
  splitNext (at3_4_7_13_from13 pw) (at3_4_7_from14 pw)

private theorem at3_4_7_from12 (pw : PinwheelBounds) : Branch [3,4,7] 12 :=
  splitNext (at3_4_7_12_from12 pw) (at3_4_7_from13 pw)

private theorem at3_4_7_from11 (pw : PinwheelBounds) : Branch [3,4,7] 11 :=
  splitNext (at3_4_7_11_from11 pw) (at3_4_7_from12 pw)

private theorem at3_4_7_from10 (pw : PinwheelBounds) : Branch [3,4,7] 10 :=
  splitNext (at3_4_7_10_from10 pw) (at3_4_7_from11 pw)

private theorem at3_4_7_from9 (pw : PinwheelBounds) : Branch [3,4,7] 9 :=
  splitNext (at3_4_7_9_from9 pw) (at3_4_7_from10 pw)

private theorem at3_4_7_from7 (pw : PinwheelBounds) : Branch [3,4,7] 7 :=
  skip (last := 8) (by decide) (by decide +kernel) (at3_4_7_from9 pw)

private theorem at3_4_8_from8 (pw : PinwheelBounds) : Branch [3,4,8] 8 :=
  leaf pw .classic slots34 [3,4] [8] 8 10 3 (by decide +kernel)

private theorem at3_4_9_from9 (pw : PinwheelBounds) : Branch [3,4,9] 9 :=
  leaf pw .classic slots34 [3,4] [9] 9 10 3 (by decide +kernel)

private theorem at3_4_10_10_from16 (pw : PinwheelBounds) : Branch [3,4,10,10] 16 :=
  leaf pw .classic slots341010 [3,4,10,10] [] 16 23 2 (by decide +kernel)

private theorem at3_4_10_10_from14 (pw : PinwheelBounds) : Branch [3,4,10,10] 14 :=
  skip (last := 15) (by decide) (by decide +kernel) (at3_4_10_10_from16 pw)

private theorem at3_4_10_10_from10 (pw : PinwheelBounds) : Branch [3,4,10,10] 10 :=
  skip (last := 13) (by decide) (by decide +kernel) (at3_4_10_10_from14 pw)

private theorem at3_4_10_11_from11 (pw : PinwheelBounds) : Branch [3,4,10,11] 11 :=
  leaf pw .classic slots34 [3,4] [10,11] 11 13 4 (by decide +kernel)

private theorem at3_4_10_12_from12 (pw : PinwheelBounds) : Branch [3,4,10,12] 12 :=
  leaf pw .classic slots34 [3,4] [10,12] 12 13 4 (by decide +kernel)

private theorem at3_4_10_13_13_from19 (pw : PinwheelBounds) : Branch [3,4,10,13,13] 19 :=
  leaf pw .classic slots34101313 [3,4,10,13,13] [] 19 37 1 (by decide +kernel)

private theorem at3_4_10_13_13_from13 (pw : PinwheelBounds) : Branch [3,4,10,13,13] 13 :=
  skip (last := 18) (by decide) (by decide +kernel) (at3_4_10_13_13_from19 pw)

private theorem at3_4_10_13_from14 (pw : PinwheelBounds) : Branch [3,4,10,13] 14 :=
  leaf pw .classic slots34 [3,4] [10,13] 14 3 1 (by decide +kernel)

private theorem at3_4_10_13_from13 (pw : PinwheelBounds) : Branch [3,4,10,13] 13 :=
  splitNext (at3_4_10_13_13_from13 pw) (at3_4_10_13_from14 pw)

private theorem at3_4_10_from14 (pw : PinwheelBounds) : Branch [3,4,10] 14 :=
  leaf pw .classic slots34 [3,4] [10] 14 3 1 (by decide +kernel)

private theorem at3_4_10_from13 (pw : PinwheelBounds) : Branch [3,4,10] 13 :=
  splitNext (at3_4_10_13_from13 pw) (at3_4_10_from14 pw)

private theorem at3_4_10_from12 (pw : PinwheelBounds) : Branch [3,4,10] 12 :=
  splitNext (at3_4_10_12_from12 pw) (at3_4_10_from13 pw)

private theorem at3_4_10_from11 (pw : PinwheelBounds) : Branch [3,4,10] 11 :=
  splitNext (at3_4_10_11_from11 pw) (at3_4_10_from12 pw)

private theorem at3_4_10_from10 (pw : PinwheelBounds) : Branch [3,4,10] 10 :=
  splitNext (at3_4_10_10_from10 pw) (at3_4_10_from11 pw)

private theorem at3_4_from11 (pw : PinwheelBounds) : Branch [3,4] 11 :=
  leaf pw .minimumFour slots34 [3,4] [] 11 13 4 (by decide +kernel)

private theorem at3_4_from10 (pw : PinwheelBounds) : Branch [3,4] 10 :=
  splitNext (at3_4_10_from10 pw) (at3_4_from11 pw)

private theorem at3_4_from9 (pw : PinwheelBounds) : Branch [3,4] 9 :=
  splitNext (at3_4_9_from9 pw) (at3_4_from10 pw)

private theorem at3_4_from8 (pw : PinwheelBounds) : Branch [3,4] 8 :=
  splitNext (at3_4_8_from8 pw) (at3_4_from9 pw)

private theorem at3_4_from7 (pw : PinwheelBounds) : Branch [3,4] 7 :=
  splitNext (at3_4_7_from7 pw) (at3_4_from8 pw)

private theorem at3_4_from6 (pw : PinwheelBounds) : Branch [3,4] 6 :=
  splitNext (at3_4_6_from6 pw) (at3_4_from7 pw)

private theorem at3_4_from5 (pw : PinwheelBounds) : Branch [3,4] 5 :=
  splitNext (at3_4_5_from5 pw) (at3_4_from6 pw)

private theorem at3_4_from4 (pw : PinwheelBounds) : Branch [3,4] 4 :=
  splitNext (at3_4_4_from4 pw) (at3_4_from5 pw)

private theorem at3_5_5_from8 (pw : PinwheelBounds) : Branch [3,5,5] 8 :=
  leaf pw .classic slots35 [3,5] [5] 8 3 1 (by decide +kernel)

private theorem at3_5_5_from5 (pw : PinwheelBounds) : Branch [3,5,5] 5 :=
  skip (last := 7) (by decide) (by decide +kernel) (at3_5_5_from8 pw)

private theorem at3_5_6_from6 (pw : PinwheelBounds) : Branch [3,5,6] 6 :=
  leaf pw .classic slots3 [3] [5,6] 6 7 4 (by decide +kernel)

private theorem at3_5_7_7_from12 (pw : PinwheelBounds) : Branch [3,5,7,7] 12 :=
  leaf pw .classic slots3577 [3,5,7,7] [] 12 23 1 (by decide +kernel)

private theorem at3_5_7_7_from7 (pw : PinwheelBounds) : Branch [3,5,7,7] 7 :=
  skip (last := 11) (by decide) (by decide +kernel) (at3_5_7_7_from12 pw)

private theorem at3_5_7_8_from11 (pw : PinwheelBounds) : Branch [3,5,7,8] 11 :=
  leaf pw .classic slots3578 [3,5,7,8] [] 11 19 1 (by decide +kernel)

private theorem at3_5_7_8_from8 (pw : PinwheelBounds) : Branch [3,5,7,8] 8 :=
  skip (last := 10) (by decide) (by decide +kernel) (at3_5_7_8_from11 pw)

private theorem at3_5_7_9_from9 (pw : PinwheelBounds) : Branch [3,5,7,9] 9 :=
  leaf pw .classic slots357 [3,5,7] [9] 9 6 1 (by decide +kernel)

private theorem at3_5_7_10_from14 (pw : PinwheelBounds) : Branch [3,5,7,10] 14 :=
  leaf pw .classic slots35710 [3,5,7,10] [] 14 21 2 (by decide +kernel)

private theorem at3_5_7_10_from13 (pw : PinwheelBounds) : Branch [3,5,7,10] 13 :=
  skip (last := 13) (by decide) (by decide +kernel) (at3_5_7_10_from14 pw)

private theorem at3_5_7_10_from10 (pw : PinwheelBounds) : Branch [3,5,7,10] 10 :=
  skip (last := 12) (by decide) (by decide +kernel) (at3_5_7_10_from13 pw)

private theorem at3_5_7_11_14_from28 (pw : PinwheelBounds) : Branch [3,5,7,11,14] 28 :=
  leaf pw .classic slots3571113 [3,5,7,11,14] [] 28 55 1 (by decide +kernel)

private theorem at3_5_7_11_14_from14 (pw : PinwheelBounds) : Branch [3,5,7,11,14] 14 :=
  skip (last := 27) (by decide) (by decide +kernel) (at3_5_7_11_14_from28 pw)

private theorem at3_5_7_11_15_from28 (pw : PinwheelBounds) : Branch [3,5,7,11,15] 28 :=
  leaf pw .classic slots3571113 [3,5,7,11,15] [] 28 55 1 (by decide +kernel)

private theorem at3_5_7_11_15_from15 (pw : PinwheelBounds) : Branch [3,5,7,11,15] 15 :=
  skip (last := 27) (by decide) (by decide +kernel) (at3_5_7_11_15_from28 pw)

private theorem at3_5_7_11_from16 (pw : PinwheelBounds) : Branch [3,5,7,11] 16 :=
  leaf pw .classic slots35711 [3,5,7,11] [] 16 11 1 (by decide +kernel)

private theorem at3_5_7_11_from15 (pw : PinwheelBounds) : Branch [3,5,7,11] 15 :=
  splitNext (at3_5_7_11_15_from15 pw) (at3_5_7_11_from16 pw)

private theorem at3_5_7_11_from14 (pw : PinwheelBounds) : Branch [3,5,7,11] 14 :=
  splitNext (at3_5_7_11_14_from14 pw) (at3_5_7_11_from15 pw)

private theorem at3_5_7_11_from11 (pw : PinwheelBounds) : Branch [3,5,7,11] 11 :=
  skip (last := 13) (by decide) (by decide +kernel) (at3_5_7_11_from14 pw)

private theorem at3_5_7_12_13_from13 (pw : PinwheelBounds) : Branch [3,5,7,12,13] 13 :=
  leaf pw .classic slots3571616 [3,5,7,12,13] [] 13 23 1 (by decide +kernel)

private theorem at3_5_7_12_14_from14 (pw : PinwheelBounds) : Branch [3,5,7,12,14] 14 :=
  leaf pw .classic slots3571616 [3,5,7,12,14] [] 14 23 1 (by decide +kernel)

private theorem at3_5_7_12_15_from15 (pw : PinwheelBounds) : Branch [3,5,7,12,15] 15 :=
  leaf pw .classic slots3571616 [3,5,7,12,15] [] 15 23 1 (by decide +kernel)

private theorem at3_5_7_12_16_from16 (pw : PinwheelBounds) : Branch [3,5,7,12,16] 16 :=
  leaf pw .classic slots3571616 [3,5,7,12,16] [] 16 23 1 (by decide +kernel)

private theorem at3_5_7_12_17_from17 (pw : PinwheelBounds) : Branch [3,5,7,12,17] 17 :=
  leaf pw .classic slots3571616 [3,5,7,12,17] [] 17 23 1 (by decide +kernel)

private theorem at3_5_7_12_18_from18 (pw : PinwheelBounds) : Branch [3,5,7,12,18] 18 :=
  leaf pw .classic slots3571616 [3,5,7,12,18] [] 18 23 1 (by decide +kernel)

private theorem at3_5_7_12_19_from19 (pw : PinwheelBounds) : Branch [3,5,7,12,19] 19 :=
  leaf pw .classic slots3571616 [3,5,7,12,19] [] 19 23 1 (by decide +kernel)

private theorem at3_5_7_12_from20 (pw : PinwheelBounds) : Branch [3,5,7,12] 20 :=
  leaf pw .classic slots35712 [3,5,7,12] [] 20 23 3 (by decide +kernel)

private theorem at3_5_7_12_from19 (pw : PinwheelBounds) : Branch [3,5,7,12] 19 :=
  splitNext (at3_5_7_12_19_from19 pw) (at3_5_7_12_from20 pw)

private theorem at3_5_7_12_from18 (pw : PinwheelBounds) : Branch [3,5,7,12] 18 :=
  splitNext (at3_5_7_12_18_from18 pw) (at3_5_7_12_from19 pw)

private theorem at3_5_7_12_from17 (pw : PinwheelBounds) : Branch [3,5,7,12] 17 :=
  splitNext (at3_5_7_12_17_from17 pw) (at3_5_7_12_from18 pw)

private theorem at3_5_7_12_from16 (pw : PinwheelBounds) : Branch [3,5,7,12] 16 :=
  splitNext (at3_5_7_12_16_from16 pw) (at3_5_7_12_from17 pw)

private theorem at3_5_7_12_from15 (pw : PinwheelBounds) : Branch [3,5,7,12] 15 :=
  splitNext (at3_5_7_12_15_from15 pw) (at3_5_7_12_from16 pw)

private theorem at3_5_7_12_from14 (pw : PinwheelBounds) : Branch [3,5,7,12] 14 :=
  splitNext (at3_5_7_12_14_from14 pw) (at3_5_7_12_from15 pw)

private theorem at3_5_7_12_from13 (pw : PinwheelBounds) : Branch [3,5,7,12] 13 :=
  splitNext (at3_5_7_12_13_from13 pw) (at3_5_7_12_from14 pw)

private theorem at3_5_7_12_from12 (pw : PinwheelBounds) : Branch [3,5,7,12] 12 :=
  skip (last := 12) (by decide) (by decide +kernel) (at3_5_7_12_from13 pw)

private theorem at3_5_7_13_from13 (pw : PinwheelBounds) : Branch [3,5,7,13] 13 :=
  leaf pw .classic slots357 [3,5,7] [13] 13 16 3 (by decide +kernel)

private theorem at3_5_7_14_from14 (pw : PinwheelBounds) : Branch [3,5,7,14] 14 :=
  leaf pw .classic slots35712 [3,5,7,14] [] 14 17 2 (by decide +kernel)

private theorem at3_5_7_15_15_from15 (pw : PinwheelBounds) : Branch [3,5,7,15,15] 15 :=
  leaf pw .classic slots3571616 [3,5,7,15,15] [] 15 23 1 (by decide +kernel)

private theorem at3_5_7_15_16_from24 (pw : PinwheelBounds) : Branch [3,5,7,15,16] 24 :=
  leaf pw .classic slots3571616 [3,5,7,15,16] [] 24 35 2 (by decide +kernel)

private theorem at3_5_7_15_16_from16 (pw : PinwheelBounds) : Branch [3,5,7,15,16] 16 :=
  skip (last := 23) (by decide) (by decide +kernel) (at3_5_7_15_16_from24 pw)

private theorem at3_5_7_15_from17 (pw : PinwheelBounds) : Branch [3,5,7,15] 17 :=
  leaf pw .classic slots357 [3,5,7] [15] 17 5 1 (by decide +kernel)

private theorem at3_5_7_15_from16 (pw : PinwheelBounds) : Branch [3,5,7,15] 16 :=
  splitNext (at3_5_7_15_16_from16 pw) (at3_5_7_15_from17 pw)

private theorem at3_5_7_15_from15 (pw : PinwheelBounds) : Branch [3,5,7,15] 15 :=
  splitNext (at3_5_7_15_15_from15 pw) (at3_5_7_15_from16 pw)

private theorem at3_5_7_16_16_from24 (pw : PinwheelBounds) : Branch [3,5,7,16,16] 24 :=
  leaf pw .classic slots3571616 [3,5,7,16,16] [] 24 35 2 (by decide +kernel)

private theorem at3_5_7_16_16_from16 (pw : PinwheelBounds) : Branch [3,5,7,16,16] 16 :=
  skip (last := 23) (by decide) (by decide +kernel) (at3_5_7_16_16_from24 pw)

private theorem at3_5_7_16_from17 (pw : PinwheelBounds) : Branch [3,5,7,16] 17 :=
  leaf pw .classic slots357Alt [3,5,7] [16] 17 9 2 (by decide +kernel)

private theorem at3_5_7_16_from16 (pw : PinwheelBounds) : Branch [3,5,7,16] 16 :=
  splitNext (at3_5_7_16_16_from16 pw) (at3_5_7_16_from17 pw)

private theorem at3_5_7_from17 (pw : PinwheelBounds) : Branch [3,5,7] 17 :=
  leaf pw .classic slots357 [3,5,7] [] 17 5 1 (by decide +kernel)

private theorem at3_5_7_from16 (pw : PinwheelBounds) : Branch [3,5,7] 16 :=
  splitNext (at3_5_7_16_from16 pw) (at3_5_7_from17 pw)

private theorem at3_5_7_from15 (pw : PinwheelBounds) : Branch [3,5,7] 15 :=
  splitNext (at3_5_7_15_from15 pw) (at3_5_7_from16 pw)

private theorem at3_5_7_from14 (pw : PinwheelBounds) : Branch [3,5,7] 14 :=
  splitNext (at3_5_7_14_from14 pw) (at3_5_7_from15 pw)

private theorem at3_5_7_from13 (pw : PinwheelBounds) : Branch [3,5,7] 13 :=
  splitNext (at3_5_7_13_from13 pw) (at3_5_7_from14 pw)

private theorem at3_5_7_from12 (pw : PinwheelBounds) : Branch [3,5,7] 12 :=
  splitNext (at3_5_7_12_from12 pw) (at3_5_7_from13 pw)

private theorem at3_5_7_from11 (pw : PinwheelBounds) : Branch [3,5,7] 11 :=
  splitNext (at3_5_7_11_from11 pw) (at3_5_7_from12 pw)

private theorem at3_5_7_from10 (pw : PinwheelBounds) : Branch [3,5,7] 10 :=
  splitNext (at3_5_7_10_from10 pw) (at3_5_7_from11 pw)

private theorem at3_5_7_from9 (pw : PinwheelBounds) : Branch [3,5,7] 9 :=
  splitNext (at3_5_7_9_from9 pw) (at3_5_7_from10 pw)

private theorem at3_5_7_from8 (pw : PinwheelBounds) : Branch [3,5,7] 8 :=
  splitNext (at3_5_7_8_from8 pw) (at3_5_7_from9 pw)

private theorem at3_5_7_from7 (pw : PinwheelBounds) : Branch [3,5,7] 7 :=
  splitNext (at3_5_7_7_from7 pw) (at3_5_7_from8 pw)

private theorem at3_5_8_8_from8 (pw : PinwheelBounds) : Branch [3,5,8,8] 8 :=
  leaf pw .classic slots3 [3] [5,8,8] 8 5 3 (by decide +kernel)

private theorem at3_5_8_9_from9 (pw : PinwheelBounds) : Branch [3,5,8,9] 9 :=
  leaf pw .classic slots3 [3] [5,8,9] 9 5 3 (by decide +kernel)

private theorem at3_5_8_10_from13 (pw : PinwheelBounds) : Branch [3,5,8,10] 13 :=
  leaf pw .classic slots35 [3,5] [8,10] 13 8 3 (by decide +kernel)

private theorem at3_5_8_10_12_from12 (pw : PinwheelBounds) : Branch [3,5,8,10,12] 12 :=
  leaf pw .classic slots3 [3] [5,8,10,12] 12 13 8 (by decide +kernel)

private theorem at3_5_8_10_from12 (pw : PinwheelBounds) : Branch [3,5,8,10] 12 :=
  splitNext (at3_5_8_10_12_from12 pw) (at3_5_8_10_from13 pw)

private theorem at3_5_8_10_from10 (pw : PinwheelBounds) : Branch [3,5,8,10] 10 :=
  skip (last := 11) (by decide) (by decide +kernel) (at3_5_8_10_from12 pw)

private theorem at3_5_8_from11 (pw : PinwheelBounds) : Branch [3,5,8] 11 :=
  leaf pw .classic slots3 [3] [5,8] 11 13 8 (by decide +kernel)

private theorem at3_5_8_from10 (pw : PinwheelBounds) : Branch [3,5,8] 10 :=
  splitNext (at3_5_8_10_from10 pw) (at3_5_8_from11 pw)

private theorem at3_5_8_from9 (pw : PinwheelBounds) : Branch [3,5,8] 9 :=
  splitNext (at3_5_8_9_from9 pw) (at3_5_8_from10 pw)

private theorem at3_5_8_from8 (pw : PinwheelBounds) : Branch [3,5,8] 8 :=
  splitNext (at3_5_8_8_from8 pw) (at3_5_8_from9 pw)

private theorem at3_5_9_from9 (pw : PinwheelBounds) : Branch [3,5,9] 9 :=
  leaf pw .classic slots3 [3] [5,9] 9 5 3 (by decide +kernel)

private theorem at3_5_10_10_from10 (pw : PinwheelBounds) : Branch [3,5,10,10] 10 :=
  leaf pw .classic slots35 [3,5] [10,10] 10 3 1 (by decide +kernel)

private theorem at3_5_10_11_from13 (pw : PinwheelBounds) : Branch [3,5,10,11] 13 :=
  leaf pw .classic slots35 [3,5] [10,11] 13 8 3 (by decide +kernel)

private theorem at3_5_10_11_12_from12 (pw : PinwheelBounds) : Branch [3,5,10,11,12] 12 :=
  leaf pw .classic slots3 [3] [5,10,11,12] 12 13 8 (by decide +kernel)

private theorem at3_5_10_11_from12 (pw : PinwheelBounds) : Branch [3,5,10,11] 12 :=
  splitNext (at3_5_10_11_12_from12 pw) (at3_5_10_11_from13 pw)

private theorem at3_5_10_11_11_from11 (pw : PinwheelBounds) : Branch [3,5,10,11,11] 11 :=
  leaf pw .classic slots3 [3] [5,10,11,11] 11 13 8 (by decide +kernel)

private theorem at3_5_10_11_from11 (pw : PinwheelBounds) : Branch [3,5,10,11] 11 :=
  splitNext (at3_5_10_11_11_from11 pw) (at3_5_10_11_from12 pw)

private theorem at3_5_10_12_from12 (pw : PinwheelBounds) : Branch [3,5,10,12] 12 :=
  leaf pw .classic slots3 [3] [5,10,12] 12 13 8 (by decide +kernel)

private theorem at3_5_10_from13 (pw : PinwheelBounds) : Branch [3,5,10] 13 :=
  leaf pw .classic slots35 [3,5] [10] 13 8 3 (by decide +kernel)

private theorem at3_5_10_from12 (pw : PinwheelBounds) : Branch [3,5,10] 12 :=
  splitNext (at3_5_10_12_from12 pw) (at3_5_10_from13 pw)

private theorem at3_5_10_from11 (pw : PinwheelBounds) : Branch [3,5,10] 11 :=
  splitNext (at3_5_10_11_from11 pw) (at3_5_10_from12 pw)

private theorem at3_5_10_from10 (pw : PinwheelBounds) : Branch [3,5,10] 10 :=
  splitNext (at3_5_10_10_from10 pw) (at3_5_10_from11 pw)

private theorem at3_5_from13 (pw : PinwheelBounds) : Branch [3,5] 13 :=
  leaf pw .classic slots35 [3,5] [] 13 8 3 (by decide +kernel)

private theorem at3_5_12_from12 (pw : PinwheelBounds) : Branch [3,5,12] 12 :=
  leaf pw .classic slots3 [3] [5,12] 12 13 8 (by decide +kernel)

private theorem at3_5_from12 (pw : PinwheelBounds) : Branch [3,5] 12 :=
  splitNext (at3_5_12_from12 pw) (at3_5_from13 pw)

private theorem at3_5_11_from11 (pw : PinwheelBounds) : Branch [3,5,11] 11 :=
  leaf pw .classic slots3 [3] [5,11] 11 13 8 (by decide +kernel)

private theorem at3_5_from11 (pw : PinwheelBounds) : Branch [3,5] 11 :=
  splitNext (at3_5_11_from11 pw) (at3_5_from12 pw)

private theorem at3_5_from10 (pw : PinwheelBounds) : Branch [3,5] 10 :=
  splitNext (at3_5_10_from10 pw) (at3_5_from11 pw)

private theorem at3_5_from9 (pw : PinwheelBounds) : Branch [3,5] 9 :=
  splitNext (at3_5_9_from9 pw) (at3_5_from10 pw)

private theorem at3_5_from8 (pw : PinwheelBounds) : Branch [3,5] 8 :=
  splitNext (at3_5_8_from8 pw) (at3_5_from9 pw)

private theorem at3_5_from7 (pw : PinwheelBounds) : Branch [3,5] 7 :=
  splitNext (at3_5_7_from7 pw) (at3_5_from8 pw)

private theorem at3_5_from6 (pw : PinwheelBounds) : Branch [3,5] 6 :=
  splitNext (at3_5_6_from6 pw) (at3_5_from7 pw)

private theorem at3_5_from5 (pw : PinwheelBounds) : Branch [3,5] 5 :=
  splitNext (at3_5_5_from5 pw) (at3_5_from6 pw)

private theorem at3_6_from6 (pw : PinwheelBounds) : Branch [3,6] 6 :=
  leaf pw .minimumFour slots3 [3] [6] 6 7 4 (by decide +kernel)

private theorem at3_7_7_7_from7 (pw : PinwheelBounds) : Branch [3,7,7,7] 7 :=
  leaf pw .classic slots377 [3,7,7] [7] 7 4 1 (by decide +kernel)

private theorem at3_7_7_8_11_from14 (pw : PinwheelBounds) : Branch [3,7,7,8,11] 14 :=
  leaf pw .classic slots377811 [3,7,7,8,11] [] 14 27 1 (by decide +kernel)

private theorem at3_7_7_8_11_from11 (pw : PinwheelBounds) : Branch [3,7,7,8,11] 11 :=
  skip (last := 13) (by decide) (by decide +kernel) (at3_7_7_8_11_from14 pw)

private theorem at3_7_7_8_from12 (pw : PinwheelBounds) : Branch [3,7,7,8] 12 :=
  leaf pw .classic slots377 [3,7,7] [8] 12 13 4 (by decide +kernel)

private theorem at3_7_7_8_from11 (pw : PinwheelBounds) : Branch [3,7,7,8] 11 :=
  splitNext (at3_7_7_8_11_from11 pw) (at3_7_7_8_from12 pw)

private theorem at3_7_7_8_from8 (pw : PinwheelBounds) : Branch [3,7,7,8] 8 :=
  skip (last := 10) (by decide) (by decide +kernel) (at3_7_7_8_from11 pw)

private theorem at3_7_7_from9 (pw : PinwheelBounds) : Branch [3,7,7] 9 :=
  leaf pw .classic slots377 [3,7,7] [] 9 11 3 (by decide +kernel)

private theorem at3_7_7_from8 (pw : PinwheelBounds) : Branch [3,7,7] 8 :=
  splitNext (at3_7_7_8_from8 pw) (at3_7_7_from9 pw)

private theorem at3_7_7_from7 (pw : PinwheelBounds) : Branch [3,7,7] 7 :=
  splitNext (at3_7_7_7_from7 pw) (at3_7_7_from8 pw)

private theorem at3_7_8_from11 (pw : PinwheelBounds) : Branch [3,7,8] 11 :=
  leaf pw .minimumFour slots3 [3] [7,8] 11 13 8 (by decide +kernel)

private theorem at3_7_8_10_from11 (pw : PinwheelBounds) : Branch [3,7,8,10] 11 :=
  leaf pw .minimumFour slots3 [3] [7,8,10] 11 13 8 (by decide +kernel)

private theorem at3_7_8_10_10_from14 (pw : PinwheelBounds) : Branch [3,7,8,10,10] 14 :=
  leaf pw .minimumFour slots3 [3] [7,8,10,10] 14 8 5 (by decide +kernel)

private theorem at3_7_8_10_10_from10 (pw : PinwheelBounds) : Branch [3,7,8,10,10] 10 :=
  skip (last := 13) (by decide) (by decide +kernel) (at3_7_8_10_10_from14 pw)

private theorem at3_7_8_10_from10 (pw : PinwheelBounds) : Branch [3,7,8,10] 10 :=
  splitNext (at3_7_8_10_10_from10 pw) (at3_7_8_10_from11 pw)

private theorem at3_7_8_from10 (pw : PinwheelBounds) : Branch [3,7,8] 10 :=
  splitNext (at3_7_8_10_from10 pw) (at3_7_8_from11 pw)

private theorem at3_7_8_9_from9 (pw : PinwheelBounds) : Branch [3,7,8,9] 9 :=
  leaf pw .minimumFour slots3 [3] [7,8,9] 9 5 3 (by decide +kernel)

private theorem at3_7_8_from9 (pw : PinwheelBounds) : Branch [3,7,8] 9 :=
  splitNext (at3_7_8_9_from9 pw) (at3_7_8_from10 pw)

private theorem at3_7_8_8_from8 (pw : PinwheelBounds) : Branch [3,7,8,8] 8 :=
  leaf pw .minimumFour slots3 [3] [7,8,8] 8 5 3 (by decide +kernel)

private theorem at3_7_8_from8 (pw : PinwheelBounds) : Branch [3,7,8] 8 :=
  splitNext (at3_7_8_8_from8 pw) (at3_7_8_from9 pw)

private theorem at3_7_9_from9 (pw : PinwheelBounds) : Branch [3,7,9] 9 :=
  leaf pw .minimumFour slots3 [3] [7,9] 9 5 3 (by decide +kernel)

private theorem at3_7_10_10_10_from17 (pw : PinwheelBounds) : Branch [3,7,10,10,10] 17 :=
  leaf pw .classic slots371010 [3,7,10,10] [10] 17 23 5 (by decide +kernel)

private theorem at3_7_10_10_10_16_from19 (pw : PinwheelBounds) : Branch [3,7,10,10,10,16] 19 :=
  leaf pw .classic slots3710101016 [3,7,10,10,10,16] [] 19 37 1 (by decide +kernel)

private theorem at3_7_10_10_10_16_from16 (pw : PinwheelBounds) : Branch [3,7,10,10,10,16] 16 :=
  skip (last := 18) (by decide) (by decide +kernel) (at3_7_10_10_10_16_from19 pw)

private theorem at3_7_10_10_10_from16 (pw : PinwheelBounds) : Branch [3,7,10,10,10] 16 :=
  splitNext (at3_7_10_10_10_16_from16 pw) (at3_7_10_10_10_from17 pw)

private theorem at3_7_10_10_10_from14 (pw : PinwheelBounds) : Branch [3,7,10,10,10] 14 :=
  skip (last := 15) (by decide) (by decide +kernel) (at3_7_10_10_10_from16 pw)

private theorem at3_7_10_10_10_from10 (pw : PinwheelBounds) : Branch [3,7,10,10,10] 10 :=
  skip (last := 13) (by decide) (by decide +kernel) (at3_7_10_10_10_from14 pw)

private theorem at3_7_10_10_from14 (pw : PinwheelBounds) : Branch [3,7,10,10] 14 :=
  leaf pw .minimumFour slots3 [3] [7,10,10] 14 8 5 (by decide +kernel)

private theorem at3_7_10_10_13_from13 (pw : PinwheelBounds) : Branch [3,7,10,10,13] 13 :=
  leaf pw .classic slots371010 [3,7,10,10] [13] 13 16 3 (by decide +kernel)

private theorem at3_7_10_10_from13 (pw : PinwheelBounds) : Branch [3,7,10,10] 13 :=
  splitNext (at3_7_10_10_13_from13 pw) (at3_7_10_10_from14 pw)

private theorem at3_7_10_10_12_from12 (pw : PinwheelBounds) : Branch [3,7,10,10,12] 12 :=
  leaf pw .minimumFour slots3 [3] [7,10,10,12] 12 13 8 (by decide +kernel)

private theorem at3_7_10_10_from12 (pw : PinwheelBounds) : Branch [3,7,10,10] 12 :=
  splitNext (at3_7_10_10_12_from12 pw) (at3_7_10_10_from13 pw)

private theorem at3_7_10_10_11_from11 (pw : PinwheelBounds) : Branch [3,7,10,10,11] 11 :=
  leaf pw .minimumFour slots3 [3] [7,10,10,11] 11 13 8 (by decide +kernel)

private theorem at3_7_10_10_from11 (pw : PinwheelBounds) : Branch [3,7,10,10] 11 :=
  splitNext (at3_7_10_10_11_from11 pw) (at3_7_10_10_from12 pw)

private theorem at3_7_10_10_from10 (pw : PinwheelBounds) : Branch [3,7,10,10] 10 :=
  splitNext (at3_7_10_10_10_from10 pw) (at3_7_10_10_from11 pw)

private theorem at3_7_10_from11 (pw : PinwheelBounds) : Branch [3,7,10] 11 :=
  leaf pw .minimumFour slots3 [3] [7,10] 11 13 8 (by decide +kernel)

private theorem at3_7_10_from10 (pw : PinwheelBounds) : Branch [3,7,10] 10 :=
  splitNext (at3_7_10_10_from10 pw) (at3_7_10_from11 pw)

private theorem at3_7_from11 (pw : PinwheelBounds) : Branch [3,7] 11 :=
  leaf pw .minimumFour slots3 [3] [7] 11 13 8 (by decide +kernel)

private theorem at3_7_from10 (pw : PinwheelBounds) : Branch [3,7] 10 :=
  splitNext (at3_7_10_from10 pw) (at3_7_from11 pw)

private theorem at3_7_from9 (pw : PinwheelBounds) : Branch [3,7] 9 :=
  splitNext (at3_7_9_from9 pw) (at3_7_from10 pw)

private theorem at3_7_from8 (pw : PinwheelBounds) : Branch [3,7] 8 :=
  splitNext (at3_7_8_from8 pw) (at3_7_from9 pw)

private theorem at3_7_from7 (pw : PinwheelBounds) : Branch [3,7] 7 :=
  splitNext (at3_7_7_from7 pw) (at3_7_from8 pw)

private theorem at3_from8 (pw : PinwheelBounds) : Branch [3] 8 :=
  leaf pw .minimumFour slots3 [3] [] 8 5 3 (by decide +kernel)

private theorem at3_from7 (pw : PinwheelBounds) : Branch [3] 7 :=
  splitNext (at3_7_from7 pw) (at3_from8 pw)

private theorem at3_from6 (pw : PinwheelBounds) : Branch [3] 6 :=
  splitNext (at3_6_from6 pw) (at3_from7 pw)

private theorem at3_from5 (pw : PinwheelBounds) : Branch [3] 5 :=
  splitNext (at3_5_from5 pw) (at3_from6 pw)

private theorem at3_from4 (pw : PinwheelBounds) : Branch [3] 4 :=
  splitNext (at3_4_from4 pw) (at3_from5 pw)

theorem at3_from3 (pw : PinwheelBounds) : Branch [3] 3 :=
  splitNext (at3_3_from3 pw) (at3_from4 pw)

end Pinwheel.KVisits.Isolation
