module
public import Update.Base

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Update

abbrev Label := Fin 5
abbrev State := Order Label
def weight (x : Label) : ℝ := if x = 0 then 9 else if x = 1 then 14 else if x = 2 then 8 else if x = 3 then 5 else 9
def start : State := .std
theorem weight_pos (x : Label) : 0 ≤ weight x := by fin_cases x <;> norm_num [weight]
structure Bits where
  x0 : Bool
  x1 : Bool
  x2 : Bool
  x3 : Bool
  x4 : Bool
  x5 : Bool
  x6 : Bool
  x7 : Bool
  x8 : Bool
  x9 : Bool
def bits (p : State) : Bits :=
  ⟨decide (p.lt 1 0), decide (p.lt 2 0), decide (p.lt 3 0), decide (p.lt 4 0), decide (p.lt 2 1), decide (p.lt 3 1), decide (p.lt 4 1), decide (p.lt 3 2), decide (p.lt 4 2), decide (p.lt 4 3)⟩

namespace Bits
def triangle (a b c : Bool) := !(a == b && b != c)
def valid (b : Bits) :=
  triangle b.x0 b.x4 b.x1 &&
  triangle b.x0 b.x5 b.x2 &&
  triangle b.x0 b.x6 b.x3 &&
  triangle b.x1 b.x7 b.x2 &&
  triangle b.x1 b.x8 b.x3 &&
  triangle b.x2 b.x9 b.x3 &&
  triangle b.x4 b.x7 b.x5 &&
  triangle b.x4 b.x8 b.x6 &&
  triangle b.x5 b.x9 b.x6 &&
  triangle b.x7 b.x9 b.x8
theorem legal (p : State) (i j k : Label) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    triangle (decide (p.lt j i)) (decide (p.lt k j)) (decide (p.lt k i)) = true := by
  have h := @p.tr k j i
  have g := @p.tr i j k
  rw [p.flip ij.symm,p.flip jk.symm,p.flip ik.symm] at g
  by_cases a : p.lt j i <;> by_cases b : p.lt k j <;> by_cases c : p.lt k i <;>
    simp [triangle,a,b,c] at h g ⊢

theorem valid_bits (p : State) : (bits p).valid = true := by
  simp only [valid,bits,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩ <;> apply legal <;> decide

def distance (a b : Bits) : ℕ :=
  (if a.x0 == b.x0 then 0 else 126) +
  (if a.x1 == b.x1 then 0 else 72) +
  (if a.x2 == b.x2 then 0 else 45) +
  (if a.x3 == b.x3 then 0 else 81) +
  (if a.x4 == b.x4 then 0 else 112) +
  (if a.x5 == b.x5 then 0 else 70) +
  (if a.x6 == b.x6 then 0 else 126) +
  (if a.x7 == b.x7 then 0 else 40) +
  (if a.x8 == b.x8 then 0 else 72) +
  (if a.x9 == b.x9 then 0 else 45)
def rank2 (b : Bits) : ℕ :=
  (if !b.x0 then 126 else 0) + (if b.x4 then 112 else 0) + (if b.x5 then 70 else 0) + (if b.x6 then 126 else 0)
def rank3 (b : Bits) : ℕ :=
  (if !b.x1 then 72 else 0) + (if !b.x4 then 112 else 0) + (if b.x7 then 40 else 0) + (if b.x8 then 72 else 0)
def rank4 (b : Bits) : ℕ :=
  (if !b.x2 then 45 else 0) + (if !b.x5 then 70 else 0) + (if !b.x7 then 40 else 0) + (if b.x9 then 45 else 0)
def rank5 (b : Bits) : ℕ :=
  (if !b.x3 then 81 else 0) + (if !b.x6 then 126 else 0) + (if !b.x8 then 72 else 0) + (if !b.x9 then 45 else 0)
def b12345 : Bits := ⟨false,false,false,false,false,false,false,false,false,false⟩
def b12435 : Bits := ⟨false,false,false,false,false,false,false,true,false,false⟩
def b13524 : Bits := ⟨false,false,false,false,true,false,true,false,false,true⟩
def b21345 : Bits := ⟨true,false,false,false,false,false,false,false,false,false⟩
def b23415 : Bits := ⟨true,true,true,false,false,false,false,false,false,false⟩
def b23451 : Bits := ⟨true,true,true,true,false,false,false,false,false,false⟩
def b24135 : Bits := ⟨true,false,true,false,false,false,false,true,false,false⟩
def b24513 : Bits := ⟨true,false,true,true,false,false,false,true,true,false⟩
def b34125 : Bits := ⟨false,true,true,false,true,true,false,false,false,false⟩
def b41235 : Bits := ⟨false,false,true,false,false,true,false,true,false,false⟩
def b41352 : Bits := ⟨false,false,true,false,true,true,true,true,false,false⟩
def b45123 : Bits := ⟨false,false,true,true,false,true,true,true,true,false⟩
def b51234 : Bits := ⟨false,false,false,true,false,false,true,false,true,true⟩
def on4 (b : Bits) : ℕ :=
  (if b.x0 then (if b.x7 then (if b.x1 then (if b.x8 then (if b.x9 then (if b.x5 then (if b.x4 then 1484963200 else 1303458240) else
  (if b.x6 then 1423322040 else 1308291600)) else
  (if b.x6 then (if b.x4 then 1402798600 else 1221293640) else
  (if b.x5 then 1106263200 else 1226127000))) else
  (if b.x3 then (if b.x4 then (if b.x6 then 1395258760 else 1280228320) else
  (if b.x5 then 1098723360 else 1218587160)) else
  (if b.x4 then 1290525040 else
  (if b.x5 then 1109020080 else 1228883880)))) else
  (if b.x3 then (if b.x6 then (if b.x5 then (if b.x9 then 1270768800 else 1188604200) else
  (if b.x2 then 1390632600 else 1478517600)) else
  (if b.x9 then (if b.x2 then 1275602160 else 1363487160) else
  (if b.x5 then 1073573760 else 1193437560))) else
  (if b.x2 then (if b.x5 then (if b.x8 then 1083870480 else 1093023120) else
  (if b.x8 then 1203734280 else 1212886920)) else
  (if b.x8 then (if b.x9 then 1379504280 else 1291619280) else 1300771920)))) else
  (if b.x2 then (if b.x9 then (if b.x8 then (if b.x4 then (if b.x5 then 1548915200 else 1668779000) else
  (if b.x6 then 1501442040 else 1386411600)) else
  (if b.x6 then (if b.x5 then 1541375360 else 1661239160) else
  (if b.x4 then 1546208720 else 1378871760))) else
  (if b.x3 then (if b.x5 then (if b.x6 then 1459210760 else 1344180320) else
  (if b.x4 then 1464044120 else 1296707160)) else
  (if b.x4 then (if b.x5 then 1354477040 else 1474340840) else 1307003880))) else
  (if b.x3 then (if b.x6 then (if b.x4 then (if b.x8 then 1756664000 else 1749124160) else
  (if b.x1 then 1589327040 else 1556637600)) else
  (if b.x8 then (if b.x1 then 1474296600 else 1441607160) else
  (if b.x4 then 1634093720 else 1466756760))) else
  (if b.x1 then (if b.x4 then (if b.x9 then 1650110840 else 1562225840) else
  (if b.x9 then 1482773880 else 1394888880)) else
  (if b.x8 then 1457624280 else
  (if b.x9 then 1466776920 else 1378891920)))))) else
  (if b.x7 then (if b.x2 then (if b.x3 then (if b.x1 then (if b.x8 then (if b.x9 then 1500980320 else 1418815720) else 1411275880) else
  (if b.x4 then (if b.x9 then 1468310200 else 1386145600) else
  (if b.x9 then 1286785920 else 1204621320))) else
  (if b.x6 then (if b.x8 then (if b.x4 then 1396442320 else 1214918040) else
  (if b.x1 then 1421572600 else 1405594960)) else
  (if b.x4 then (if b.x1 then 1306542160 else 1290564520) else
  (if b.x8 then 1099887600 else 1109040240)))) else
  (if b.x9 then (if b.x3 then (if b.x4 then 1556195200 else
  (if b.x5 then 1374670920 else 1511380920)) else
  (if b.x5 then (if b.x4 then 1572212320 else 1390688040) else
  (if b.x6 then 1521677640 else 1406647200))) else
  (if b.x8 then (if b.x6 then (if b.x4 then 1484327320 else 1302803040) else
  (if b.x5 then 1187772600 else 1324482600)) else
  (if b.x4 then (if b.x6 then 1493479960 else 1378449520) else
  (if b.x5 then 1196925240 else 1333635240))))) else
  (if b.x1 then (if b.x3 then (if b.x2 then (if b.x8 then 1564932320 else
  (if b.x9 then 1557392480 else 1475227880)) else
  (if b.x5 then (if b.x8 then 1652817320 else 1645277480) else
  (if b.x8 then 1789527320 else 1781987480))) else
  (if b.x6 then (if b.x9 then (if b.x5 then 1661294600 else 1792284200) else
  (if b.x2 then 1485524600 else 1573409600)) else
  (if b.x5 then (if b.x2 then 1370494160 else 1458379160) else
  (if b.x9 then 1677253760 else 1595089160)))) else
  (if b.x8 then (if b.x3 then (if b.x4 then (if b.x5 then 1634315200 else 1756837880) else 1589500920) else
  (if b.x4 then (if b.x5 then 1647270800 else 1767134600) else
  (if b.x6 then 1599797640 else 1484767200))) else
  (if b.x9 then (if b.x6 then (if b.x5 then 1642165280 else 1762029080) else
  (if b.x4 then 1646998640 else 1493919840)) else
  (if b.x5 then (if b.x6 then 1560000680 else 1444970240) else
  (if b.x4 then 1564834040 else 1411755240)))))))
def off4 (b : Bits) : ℕ :=
  (if b.x0 then (if b.x7 then (if b.x1 then (if b.x8 then (if b.x9 then (if b.x5 then (if b.x4 then 789 else 677) else
  (if b.x6 then 677 else 551)) else
  (if b.x6 then (if b.x4 then 744 else 632) else 506)) else
  (if b.x3 then (if b.x4 then (if b.x6 then 672 else 546) else 434) else
  (if b.x4 then 465 else 353))) else
  (if b.x3 then (if b.x6 then (if b.x5 then (if b.x9 then 605 else 560) else 605) else
  (if b.x9 then 479 else 434)) else
  (if b.x2 then (if b.x5 then (if b.x8 then 353 else 281) else
  (if b.x8 then 353 else 281)) else
  (if b.x8 then (if b.x9 then 398 else 353) else 281)))) else
  (if b.x2 then (if b.x9 then (if b.x8 then (if b.x4 then 789 else
  (if b.x6 then 677 else 551)) else
  (if b.x6 then 717 else
  (if b.x4 then 591 else 479))) else
  (if b.x3 then (if b.x5 then (if b.x6 then 672 else 546) else
  (if b.x4 then 546 else 434)) else
  (if b.x4 then 465 else 353))) else
  (if b.x3 then (if b.x6 then (if b.x4 then (if b.x8 then 789 else 717) else
  (if b.x1 then 677 else 605)) else
  (if b.x8 then (if b.x1 then 551 else 479) else
  (if b.x4 then 591 else 479))) else
  (if b.x1 then (if b.x4 then (if b.x9 then 510 else 465) else
  (if b.x9 then 398 else 353)) else
  (if b.x8 then 398 else
  (if b.x9 then 326 else 281)))))) else
  (if b.x7 then (if b.x2 then (if b.x3 then (if b.x1 then (if b.x8 then (if b.x9 then 663 else 618) else 546) else
  (if b.x4 then (if b.x9 then 591 else 546) else
  (if b.x9 then 479 else 434))) else
  (if b.x6 then (if b.x8 then (if b.x4 then 465 else 353) else
  (if b.x1 then 465 else 393)) else
  (if b.x4 then (if b.x1 then 339 else 267) else
  (if b.x8 then 227 else 155)))) else
  (if b.x9 then (if b.x3 then (if b.x4 then 591 else 479) else
  (if b.x5 then (if b.x4 then 510 else 398) else
  (if b.x6 then 398 else 272))) else
  (if b.x8 then (if b.x6 then (if b.x4 then 465 else 353) else 227) else
  (if b.x4 then (if b.x6 then 393 else 267) else 155)))) else
  (if b.x1 then (if b.x3 then (if b.x2 then (if b.x8 then 663 else
  (if b.x9 then 591 else 546)) else
  (if b.x5 then (if b.x8 then 663 else 591) else
  (if b.x8 then 663 else 591))) else
  (if b.x6 then (if b.x9 then 510 else 465) else
  (if b.x5 then 339 else
  (if b.x9 then 384 else 339)))) else
  (if b.x8 then (if b.x3 then (if b.x4 then 591 else 479) else
  (if b.x4 then 510 else
  (if b.x6 then 398 else 272))) else
  (if b.x9 then (if b.x6 then 438 else
  (if b.x4 then 312 else 200)) else
  (if b.x5 then (if b.x6 then 393 else 267) else
  (if b.x4 then 267 else 155)))))))
def on43 (b : Bits) : ℕ :=
  (if b.x0 then (if b.x7 then (if b.x1 then (if b.x8 then (if b.x9 then (if b.x5 then (if b.x4 then 72608830 else 85325310) else
  (if b.x6 then 85325310 else 71019270)) else
  (if b.x6 then (if b.x4 then 67499530 else 80216010) else 65909970)) else
  (if b.x3 then (if b.x4 then (if b.x6 then 59324650 else 45018610) else 57735090) else
  (if b.x4 then 35821870 else 48538350))) else
  (if b.x3 then (if b.x6 then (if b.x5 then (if b.x9 then 93500190 else 88390890) else 93500190) else
  (if b.x9 then 79194150 else 74084850)) else
  (if b.x2 then (if b.x5 then (if b.x8 then 64888110 else 56713230) else
  (if b.x8 then 64888110 else 56713230)) else
  (if b.x8 then (if b.x9 then 69997410 else 64888110) else 56713230)))) else
  (if b.x2 then (if b.x9 then (if b.x8 then (if b.x4 then 68067230 else
  (if b.x6 then 80783710 else 66477670)) else
  (if b.x6 then 59892350 else
  (if b.x4 then 45586310 else 58302790))) else
  (if b.x3 then (if b.x5 then (if b.x6 then 54783050 else 40477010) else
  (if b.x4 then 40477010 else 53193490)) else
  (if b.x4 then 31280270 else 43996750))) else
  (if b.x3 then (if b.x6 then (if b.x4 then (if b.x8 then 68067230 else 59892350) else
  (if b.x1 then 80783710 else 88958590)) else
  (if b.x8 then (if b.x1 then 66477670 else 74652550) else
  (if b.x4 then 45586310 else 58302790))) else
  (if b.x1 then (if b.x4 then (if b.x9 then 36389570 else 31280270) else
  (if b.x9 then 49106050 else 43996750)) else
  (if b.x8 then 65455810 else
  (if b.x9 then 57280930 else 52171630)))))) else
  (if b.x7 then (if b.x2 then (if b.x3 then (if b.x1 then (if b.x8 then (if b.x9 then 58302790 else 53193490) else 45018610) else
  (if b.x4 then (if b.x9 then 66477670 else 61368370) else
  (if b.x9 then 79194150 else 74084850))) else
  (if b.x6 then (if b.x8 then (if b.x4 then 52171630 else 64888110) else
  (if b.x1 then 35821870 else 43996750)) else
  (if b.x4 then (if b.x1 then 21515830 else 29690710) else
  (if b.x8 then 50582070 else 42407190)))) else
  (if b.x9 then (if b.x3 then (if b.x4 then 66477670 else 79194150) else
  (if b.x5 then (if b.x4 then 57280930 else 69997410) else
  (if b.x6 then 69997410 else 55691370))) else
  (if b.x8 then (if b.x6 then (if b.x4 then 52171630 else 64888110) else 50582070) else
  (if b.x4 then (if b.x6 then 43996750 else 29690710) else 42407190)))) else
  (if b.x1 then (if b.x3 then (if b.x2 then (if b.x8 then 53761190 else
  (if b.x9 then 45586310 else 40477010)) else
  (if b.x5 then (if b.x8 then 53761190 else 45586310) else
  (if b.x8 then 53761190 else 45586310))) else
  (if b.x6 then (if b.x9 then 36389570 else 31280270) else
  (if b.x5 then 16974230 else
  (if b.x9 then 22083530 else 16974230)))) else
  (if b.x8 then (if b.x3 then (if b.x4 then 61936070 else 74652550) else
  (if b.x4 then 52739330 else
  (if b.x6 then 65455810 else 51149770))) else
  (if b.x9 then (if b.x6 then 44564450 else
  (if b.x4 then 30258410 else 42974890)) else
  (if b.x5 then (if b.x6 then 39455150 else 25149110) else
  (if b.x4 then 25149110 else 37865590)))))))
def off43 (b : Bits) : ℕ :=
  (if b.x0 then (if b.x7 then (if b.x1 then (if b.x8 then (if b.x9 then (if b.x5 then 829 else
  (if b.x6 then 829 else 703)) else
  (if b.x6 then 784 else 658)) else
  (if b.x3 then (if b.x4 then (if b.x6 then 712 else 586) else 586) else 505)) else
  (if b.x3 then (if b.x6 then (if b.x5 then (if b.x9 then 829 else 784) else 829) else
  (if b.x9 then 703 else 658)) else
  (if b.x2 then (if b.x5 then (if b.x8 then 577 else 505) else
  (if b.x8 then 577 else 505)) else
  (if b.x8 then (if b.x9 then 622 else 577) else 505)))) else
  (if b.x2 then (if b.x9 then (if b.x8 then (if b.x4 then 789 else
  (if b.x6 then 789 else 663)) else
  (if b.x6 then 717 else 591)) else
  (if b.x3 then (if b.x5 then (if b.x6 then 672 else 546) else 546) else 465)) else
  (if b.x3 then (if b.x6 then (if b.x4 then (if b.x8 then 789 else 717) else 789) else
  (if b.x8 then 663 else 591)) else
  (if b.x1 then (if b.x4 then (if b.x9 then 510 else 465) else
  (if b.x9 then 510 else 465)) else
  (if b.x8 then 582 else
  (if b.x9 then 510 else 465)))))) else
  (if b.x7 then (if b.x2 then (if b.x3 then (if b.x1 then (if b.x8 then (if b.x9 then 703 else 658) else 586) else
  (if b.x4 then (if b.x9 then 703 else 658) else
  (if b.x9 then 703 else 658))) else
  (if b.x6 then (if b.x8 then 577 else 505) else
  (if b.x4 then 379 else
  (if b.x8 then 451 else 379)))) else
  (if b.x9 then (if b.x3 then 703 else
  (if b.x5 then 622 else
  (if b.x6 then 622 else 496))) else
  (if b.x8 then (if b.x6 then 577 else 451) else
  (if b.x4 then (if b.x6 then 505 else 379) else 379)))) else
  (if b.x1 then (if b.x3 then (if b.x2 then (if b.x8 then 663 else
  (if b.x9 then 591 else 546)) else
  (if b.x5 then (if b.x8 then 663 else 591) else
  (if b.x8 then 663 else 591))) else
  (if b.x6 then (if b.x9 then 510 else 465) else
  (if b.x5 then 339 else
  (if b.x9 then 384 else 339)))) else
  (if b.x8 then (if b.x3 then 663 else
  (if b.x4 then 582 else
  (if b.x6 then 582 else 456))) else
  (if b.x9 then (if b.x6 then 510 else 384) else
  (if b.x5 then (if b.x6 then 465 else 339) else 339))))))
def on42 (b : Bits) : ℕ :=
  (if b.x0 then (if b.x7 then (if b.x1 then (if b.x8 then (if b.x9 then (if b.x5 then (if b.x4 then 817649770 else 712961130) else 640156930) else
  (if b.x6 then (if b.x4 then 864452470 else 759763830) else
  (if b.x5 then 759763830 else 686959630))) else
  (if b.x3 then (if b.x4 then 922644310 else
  (if b.x5 then 817955670 else 745151470)) else
  (if b.x4 then 1006889170 else
  (if b.x5 then 902200530 else 829396330)))) else
  (if b.x3 then (if b.x6 then (if b.x5 then (if b.x9 then 729653610 else 776456310) else
  (if b.x2 then 656849410 else 651980770)) else
  (if b.x9 then (if b.x2 then 656849410 else 651980770) else
  (if b.x5 then 776456310 else 703652110))) else
  (if b.x2 then (if b.x5 then (if b.x8 then 860701170 else 935585490) else
  (if b.x8 then 787896970 else 862781290)) else
  (if b.x8 then (if b.x9 then 736225630 else 783028330) else 843654490)))) else
  (if b.x2 then (if b.x9 then (if b.x8 then (if b.x4 then (if b.x5 then 776047370 else 703243170) else 612722530) else
  (if b.x6 then (if b.x5 then 834239210 else 761435010) else
  (if b.x4 then 761435010 else 670914370))) else
  (if b.x3 then (if b.x5 then 881041910 else
  (if b.x4 then 808237710 else 717717070)) else
  (if b.x4 then (if b.x5 then 965286770 else 892482570) else 801961930))) else
  (if b.x3 then (if b.x6 then (if b.x4 then (if b.x8 then 698374530 else 756566370) else
  (if b.x1 then 607853890 else 624546370)) else
  (if b.x8 then (if b.x1 then 607853890 else 624546370) else
  (if b.x4 then 756566370 else 666045730))) else
  (if b.x1 then (if b.x4 then (if b.x9 then 840811230 else 887613930) else
  (if b.x9 then 750290590 else 797093290)) else
  (if b.x8 then 708791230 else
  (if b.x9 then 769417390 else 816220090)))))) else
  (if b.x7 then (if b.x2 then (if b.x3 then (if b.x1 then (if b.x8 then (if b.x9 then 948697330 else 995500030) else 1053691870) else
  (if b.x4 then (if b.x9 then 965409130 else 1012211830) else
  (if b.x9 then 860701170 else 907503870))) else
  (if b.x6 then (if b.x8 then (if b.x4 then 1096456690 else 991748730) else
  (if b.x1 then 1137936730 else 1171341010)) else
  (if b.x4 then (if b.x1 then 1137936730 else 1171341010) else
  (if b.x8 then 991748730 else 1066633050)))) else
  (if b.x9 then (if b.x3 then (if b.x4 then 946263010 else
  (if b.x5 then 841574370 else 768770170)) else
  (if b.x5 then (if b.x4 then 1030507870 else 925819230) else 853015030)) else
  (if b.x8 then (if b.x6 then (if b.x4 then 1077310570 else 972621930) else
  (if b.x5 then 972621930 else 899817730)) else
  (if b.x4 then 1137936730 else
  (if b.x5 then 1047506250 else 974702050))))) else
  (if b.x1 then (if b.x3 then (if b.x2 then (if b.x8 then 907094930 else
  (if b.x9 then 965286770 else 1012089470)) else
  (if b.x5 then (if b.x8 then 887968130 else 946159970) else
  (if b.x8 then 815163930 else 873355770))) else
  (if b.x6 then (if b.x9 then (if b.x5 then 1030404830 else 957600630) else
  (if b.x2 then 1096334330 else 1077207530)) else
  (if b.x5 then (if b.x2 then 1096334330 else 1077207530) else
  (if b.x9 then 957600630 else 1004403330)))) else
  (if b.x8 then (if b.x3 then (if b.x4 then (if b.x5 then 904660610 else 831856410) else 741335770) else
  (if b.x4 then (if b.x5 then 988905470 else 916101270) else 825580630)) else
  (if b.x9 then (if b.x6 then (if b.x5 then 1049531630 else 976727430) else
  (if b.x4 then 976727430 else 900464950)) else
  (if b.x5 then 1096334330 else
  (if b.x4 then 1023530130 else 947267650)))))))
def off42 (b : Bits) : ℕ :=
  (if b.x0 then (if b.x7 then (if b.x1 then (if b.x8 then (if b.x9 then (if b.x5 then (if b.x4 then 859 else 747) else
  (if b.x6 then 677 else 551)) else
  (if b.x6 then (if b.x4 then 814 else 702) else
  (if b.x5 then 576 else 506))) else
  (if b.x3 then (if b.x4 then (if b.x6 then 742 else 616) else
  (if b.x5 then 504 else 434)) else
  (if b.x4 then 535 else
  (if b.x5 then 423 else 353)))) else
  (if b.x3 then (if b.x6 then (if b.x5 then (if b.x9 then 675 else 630) else 605) else
  (if b.x9 then 479 else
  (if b.x5 then 504 else 434))) else
  (if b.x2 then (if b.x5 then (if b.x8 then 423 else 351) else
  (if b.x8 then 353 else 281)) else
  (if b.x8 then (if b.x9 then 398 else 353) else 281)))) else
  (if b.x2 then (if b.x9 then (if b.x8 then (if b.x4 then (if b.x5 then 859 else 789) else
  (if b.x6 then 677 else 551)) else
  (if b.x6 then (if b.x5 then 787 else 717) else
  (if b.x4 then 591 else 479))) else
  (if b.x3 then (if b.x5 then (if b.x6 then 742 else 616) else
  (if b.x4 then 546 else 434)) else
  (if b.x4 then (if b.x5 then 535 else 465) else 353))) else
  (if b.x3 then (if b.x6 then (if b.x4 then (if b.x8 then 789 else 717) else
  (if b.x1 then 677 else 605)) else
  (if b.x8 then (if b.x1 then 551 else 479) else
  (if b.x4 then 591 else 479))) else
  (if b.x1 then (if b.x4 then (if b.x9 then 510 else 465) else
  (if b.x9 then 398 else 353)) else
  (if b.x8 then 398 else
  (if b.x9 then 326 else 281)))))) else
  (if b.x7 then (if b.x2 then (if b.x3 then (if b.x1 then (if b.x8 then (if b.x9 then 859 else 814) else 742) else
  (if b.x4 then (if b.x9 then 787 else 742) else
  (if b.x9 then 675 else 630))) else
  (if b.x6 then (if b.x8 then (if b.x4 then 661 else 549) else
  (if b.x1 then 661 else 589)) else
  (if b.x4 then (if b.x1 then 535 else 463) else
  (if b.x8 then 423 else 351)))) else
  (if b.x9 then (if b.x3 then (if b.x4 then 787 else
  (if b.x5 then 675 else 605)) else
  (if b.x5 then (if b.x4 then 706 else 594) else
  (if b.x6 then 524 else 398))) else
  (if b.x8 then (if b.x6 then (if b.x4 then 661 else 549) else
  (if b.x5 then 423 else 353)) else
  (if b.x4 then (if b.x6 then 589 else 463) else
  (if b.x5 then 351 else 281))))) else
  (if b.x1 then (if b.x3 then (if b.x2 then (if b.x8 then 899 else
  (if b.x9 then 827 else 782)) else
  (if b.x5 then (if b.x8 then 859 else 787) else
  (if b.x8 then 789 else 717))) else
  (if b.x6 then (if b.x9 then (if b.x5 then 706 else 636) else
  (if b.x2 then 701 else 661)) else
  (if b.x5 then (if b.x2 then 575 else 535) else
  (if b.x9 then 510 else 465)))) else
  (if b.x8 then (if b.x3 then (if b.x4 then (if b.x5 then 787 else 717) else 605) else
  (if b.x4 then (if b.x5 then 706 else 636) else
  (if b.x6 then 524 else 398))) else
  (if b.x9 then (if b.x6 then (if b.x5 then 634 else 564) else
  (if b.x4 then 438 else 326)) else
  (if b.x5 then (if b.x6 then 589 else 463) else
  (if b.x4 then 393 else 281)))))))
def on425 (b : Bits) : ℕ :=
  (if b.x0 then (if b.x7 then (if b.x1 then (if b.x8 then (if b.x9 then (if b.x5 then (if b.x4 then 511588770 else 537554850) else
  (if b.x6 then 509109370 else 640156930)) else
  (if b.x6 then (if b.x4 then 558391470 else 584357550) else
  (if b.x5 then 715405110 else 686959630))) else
  (if b.x3 then (if b.x4 then (if b.x6 then 616583310 else 747630870) else
  (if b.x5 then 787855110 else 745151470)) else
  (if b.x4 then 831875730 else
  (if b.x5 then 872099970 else 829396330)))) else
  (if b.x3 then (if b.x6 then (if b.x5 then (if b.x9 then 554247330 else 601050030) else
  (if b.x2 then 525801850 else 520933210)) else
  (if b.x9 then (if b.x2 then 656849410 else 651980770) else
  (if b.x5 then 732097590 else 703652110))) else
  (if b.x2 then (if b.x5 then (if b.x8 then 816342450 else 891226770) else
  (if b.x8 then 787896970 else 862781290)) else
  (if b.x8 then (if b.x9 then 736225630 else 783028330) else 843654490)))) else
  (if b.x2 then (if b.x9 then (if b.x8 then (if b.x4 then (if b.x5 then 484154370 else 455708890) else
  (if b.x6 then 481674970 else 612722530)) else
  (if b.x6 then (if b.x5 then 542346210 else 513900730) else
  (if b.x4 then 644948290 else 670914370))) else
  (if b.x3 then (if b.x5 then (if b.x6 then 589148910 else 720196470) else
  (if b.x4 then 691750990 else 717717070)) else
  (if b.x4 then (if b.x5 then 804441330 else 775995850) else 801961930))) else
  (if b.x3 then (if b.x6 then (if b.x4 then (if b.x8 then 450840250 else 509032090) else
  (if b.x1 then 476806330 else 493498810)) else
  (if b.x8 then (if b.x1 then 607853890 else 624546370) else
  (if b.x4 then 640079650 else 666045730))) else
  (if b.x1 then (if b.x4 then (if b.x9 then 724324510 else 771127210) else
  (if b.x9 then 750290590 else 797093290)) else
  (if b.x8 then 708791230 else
  (if b.x9 then 769417390 else 816220090)))))) else
  (if b.x7 then (if b.x2 then (if b.x3 then (if b.x1 then (if b.x8 then (if b.x9 then 497330610 else 544133310) else 602325150) else
  (if b.x4 then (if b.x9 then 514023090 else 560825790) else
  (if b.x9 then 539989170 else 586791870))) else
  (if b.x6 then (if b.x8 then (if b.x4 then 645070650 else 671036730) else
  (if b.x1 then 686570010 else 719954970)) else
  (if b.x4 then (if b.x1 then 817617570 else 851002530) else
  (if b.x8 then 802084290 else 876968610)))) else
  (if b.x9 then (if b.x3 then (if b.x4 then 509154450 else
  (if b.x5 then 535120530 else 506675050)) else
  (if b.x5 then (if b.x4 then 593399310 else 619365390) else
  (if b.x6 then 590919910 else 721967470))) else
  (if b.x8 then (if b.x6 then (if b.x4 then 640202010 else 666168090) else
  (if b.x5 then 797215650 else 768770170)) else
  (if b.x4 then (if b.x6 then 700828170 else 831875730) else
  (if b.x5 then 872099970 else 843654490))))) else
  (if b.x1 then (if b.x3 then (if b.x2 then (if b.x8 then 469896210 else
  (if b.x9 then 528088050 else 574890750)) else
  (if b.x5 then (if b.x8 then 465027570 else 523219410) else
  (if b.x8 then 436582090 else 494773930))) else
  (if b.x6 then (if b.x9 then (if b.x5 then 607464270 else 579018790) else
  (if b.x2 then 659135610 else 654266970)) else
  (if b.x5 then (if b.x2 then 790183170 else 785314530) else
  (if b.x9 then 710066350 else 756869050)))) else
  (if b.x8 then (if b.x3 then (if b.x4 then (if b.x5 then 481720050 else 453274570) else 479240650) else
  (if b.x4 then (if b.x5 then 565964910 else 537519430) else
  (if b.x6 then 563485510 else 694533070))) else
  (if b.x9 then (if b.x6 then (if b.x5 then 626591070 else 598145590) else
  (if b.x4 then 729193150 else 769417390)) else
  (if b.x5 then (if b.x6 then 673393770 else 804441330) else
  (if b.x4 then 775995850 else 816220090)))))))
def off425 (b : Bits) : ℕ :=
  (if b.x0 then (if b.x7 then (if b.x1 then (if b.x8 then (if b.x9 then (if b.x5 then (if b.x4 then 859 else 747) else 677) else
  (if b.x6 then (if b.x4 then 859 else 747) else
  (if b.x5 then 747 else 677))) else
  (if b.x3 then (if b.x4 then 859 else
  (if b.x5 then 747 else 677)) else
  (if b.x4 then 859 else
  (if b.x5 then 747 else 677)))) else
  (if b.x3 then (if b.x6 then (if b.x5 then 675 else 605) else
  (if b.x9 then 605 else
  (if b.x5 then 675 else 605))) else
  (if b.x2 then (if b.x5 then 675 else 605) else 605))) else
  (if b.x2 then (if b.x9 then (if b.x8 then (if b.x4 then (if b.x5 then 859 else 789) else 677) else
  (if b.x6 then (if b.x5 then 859 else 789) else
  (if b.x4 then 789 else 677))) else
  (if b.x3 then (if b.x5 then 859 else
  (if b.x4 then 789 else 677)) else
  (if b.x4 then (if b.x5 then 859 else 789) else 677))) else
  (if b.x3 then (if b.x6 then (if b.x4 then 789 else
  (if b.x1 then 677 else 605)) else
  (if b.x8 then (if b.x1 then 677 else 605) else
  (if b.x4 then 789 else 677))) else
  (if b.x1 then (if b.x4 then 789 else 677) else 605)))) else
  (if b.x7 then (if b.x2 then (if b.x3 then (if b.x1 then 859 else
  (if b.x4 then 787 else 675)) else
  (if b.x6 then (if b.x8 then (if b.x4 then 787 else 675) else
  (if b.x1 then 859 else 787)) else
  (if b.x4 then (if b.x1 then 859 else 787) else 675))) else
  (if b.x9 then (if b.x3 then (if b.x4 then 787 else
  (if b.x5 then 675 else 605)) else
  (if b.x5 then (if b.x4 then 787 else 675) else 605)) else
  (if b.x8 then (if b.x6 then (if b.x4 then 787 else 675) else
  (if b.x5 then 675 else 605)) else
  (if b.x4 then 787 else
  (if b.x5 then 675 else 605))))) else
  (if b.x1 then (if b.x3 then (if b.x2 then 899 else
  (if b.x5 then 859 else 789)) else
  (if b.x6 then (if b.x9 then (if b.x5 then 859 else 789) else
  (if b.x2 then 899 else 859)) else
  (if b.x5 then (if b.x2 then 899 else 859) else 789))) else
  (if b.x8 then (if b.x3 then (if b.x4 then (if b.x5 then 787 else 717) else 605) else
  (if b.x4 then (if b.x5 then 787 else 717) else 605)) else
  (if b.x9 then (if b.x6 then (if b.x5 then 787 else 717) else
  (if b.x4 then 717 else 605)) else
  (if b.x5 then 787 else
  (if b.x4 then 717 else 605)))))))
def on4253 (b : Bits) : ℕ :=
  (if b.x0 then (if b.x7 then (if b.x1 then (if b.x8 then (if b.x9 then (if b.x5 then (if b.x4 then 332975370 else 404201770) else
  (if b.x6 then 379249990 else 372961330)) else
  (if b.x6 then (if b.x4 then 330729420 else 401955820) else
  (if b.x5 then 401955820 else 370715380))) else
  (if b.x3 then (if b.x4 then 284941020 else
  (if b.x5 then 356167420 else 324926980)) else
  (if b.x4 then 268900590 else
  (if b.x5 then 340126990 else 308886550)))) else
  (if b.x3 then (if b.x6 then (if b.x5 then (if b.x9 then 449990170 else 447744220) else
  (if b.x2 then 425038390 else 422415700)) else
  (if b.x9 then (if b.x2 then 418749730 else 416127040) else
  (if b.x5 then 447744220 else 416503780))) else
  (if b.x2 then (if b.x5 then (if b.x8 then 431703790 else 385915390) else
  (if b.x8 then 400463350 else 354674950)) else
  (if b.x8 then (if b.x9 then 385828450 else 383582500) else 337794100)))) else
  (if b.x2 then (if b.x9 then (if b.x8 then (if b.x4 then (if b.x5 then 307537370 else 282585590) else
  (if b.x6 then 353811990 else 347523330)) else
  (if b.x6 then (if b.x5 then 261748970 else 236797190) else
  (if b.x4 then 230508530 else 301734930))) else
  (if b.x3 then (if b.x5 then 259503020 else
  (if b.x4 then 228262580 else 299488980)) else
  (if b.x4 then (if b.x5 then 243462590 else 212222150) else 283448550))) else
  (if b.x3 then (if b.x6 then (if b.x4 then (if b.x8 then 279962900 else 234174500) else
  (if b.x1 then 351189300 else 396977700)) else
  (if b.x8 then (if b.x1 then 344900640 else 390689040) else
  (if b.x4 then 227885840 else 299112240))) else
  (if b.x1 then (if b.x4 then (if b.x9 then 211845410 else 209599460) else
  (if b.x9 then 283071810 else 280825860)) else
  (if b.x8 then 360390450 else
  (if b.x9 then 314602050 else 312356100)))))) else
  (if b.x7 then (if b.x2 then (if b.x3 then (if b.x1 then (if b.x8 then (if b.x9 then 332975370 else 330729420) else 284941020) else
  (if b.x4 then (if b.x9 then 378763770 else 376517820) else
  (if b.x9 then 449990170 else 447744220))) else
  (if b.x6 then (if b.x8 then (if b.x4 then 360477390 else 431703790) else
  (if b.x1 then 268900590 else 314688990)) else
  (if b.x4 then (if b.x1 then 268900590 else 314688990) else
  (if b.x8 then 431703790 else 385915390)))) else
  (if b.x9 then (if b.x3 then (if b.x4 then 376141080 else
  (if b.x5 then 447367480 else 422415700)) else
  (if b.x5 then (if b.x4 then 345842490 else 417068890) else 392117110)) else
  (if b.x8 then (if b.x6 then (if b.x4 then 343596540 else 414822940) else
  (if b.x5 then 414822940 else 389871160)) else
  (if b.x4 then 297808140 else
  (if b.x5 then 369034540 else 344082760))))) else
  (if b.x1 then (if b.x3 then (if b.x2 then (if b.x8 then 307537370 else
  (if b.x9 then 261748970 else 259503020)) else
  (if b.x5 then (if b.x8 then 304914680 else 259126280) else
  (if b.x8 then 279962900 else 234174500))) else
  (if b.x6 then (if b.x9 then (if b.x5 then 243085850 else 218134070) else
  (if b.x2 then 243462590 else 240839900)) else
  (if b.x5 then (if b.x2 then 243462590 else 240839900) else
  (if b.x9 then 218134070 else 215888120)))) else
  (if b.x8 then (if b.x3 then (if b.x4 then (if b.x5 then 350703080 else 325751300) else 396977700) else
  (if b.x4 then (if b.x5 then 320404490 else 295452710) else 366679110)) else
  (if b.x9 then (if b.x6 then (if b.x5 then 274616090 else 249664310) else
  (if b.x4 then 249664310 else 320890710)) else
  (if b.x5 then 272370140 else
  (if b.x4 then 247418360 else 318644760)))))))
def off4253 (b : Bits) : ℕ :=
  (if b.x0 then (if b.x7 then (if b.x1 then (if b.x8 then (if b.x9 then (if b.x5 then 971 else 901) else
  (if b.x6 then 971 else
  (if b.x5 then 971 else 901))) else
  (if b.x3 then (if b.x4 then 899 else
  (if b.x5 then 899 else 829)) else
  (if b.x4 then 899 else
  (if b.x5 then 899 else 829)))) else
  (if b.x3 then (if b.x6 then (if b.x5 then 971 else 901) else
  (if b.x9 then 901 else
  (if b.x5 then 971 else 901))) else
  (if b.x2 then (if b.x5 then (if b.x8 then 971 else 899) else
  (if b.x8 then 901 else 829)) else
  (if b.x8 then 901 else 829)))) else
  (if b.x2 then (if b.x9 then (if b.x8 then (if b.x4 then (if b.x5 then 931 else 861) else 861) else
  (if b.x6 then (if b.x5 then 859 else 789) else 789)) else
  (if b.x3 then (if b.x5 then 859 else 789) else
  (if b.x4 then (if b.x5 then 859 else 789) else 789))) else
  (if b.x3 then (if b.x6 then (if b.x4 then (if b.x8 then 861 else 789) else 861) else
  (if b.x8 then 861 else 789)) else
  (if b.x1 then 789 else
  (if b.x8 then 861 else 789))))) else
  (if b.x7 then (if b.x2 then (if b.x3 then (if b.x1 then (if b.x8 then 971 else 899) else 971) else
  (if b.x6 then (if b.x8 then 971 else 899) else
  (if b.x4 then 899 else
  (if b.x8 then 971 else 899)))) else
  (if b.x9 then (if b.x3 then (if b.x4 then 971 else
  (if b.x5 then 971 else 901)) else
  (if b.x5 then 971 else 901)) else
  (if b.x8 then (if b.x6 then 971 else
  (if b.x5 then 971 else 901)) else
  (if b.x4 then 899 else
  (if b.x5 then 899 else 829))))) else
  (if b.x1 then (if b.x3 then (if b.x2 then (if b.x8 then 971 else 899) else
  (if b.x5 then (if b.x8 then 931 else 859) else
  (if b.x8 then 861 else 789))) else
  (if b.x6 then (if b.x9 then (if b.x5 then 859 else 789) else
  (if b.x2 then 899 else 859)) else
  (if b.x5 then (if b.x2 then 899 else 859) else 789))) else
  (if b.x8 then (if b.x3 then (if b.x4 then (if b.x5 then 931 else 861) else 861) else
  (if b.x4 then (if b.x5 then 931 else 861) else 861)) else
  (if b.x9 then (if b.x6 then (if b.x5 then 859 else 789) else 789) else
  (if b.x5 then 859 else 789))))))
def on4254 (b : Bits) : ℕ :=
  (if b.x0 then (if b.x7 then (if b.x1 then (if b.x8 then (if b.x9 then (if b.x5 then (if b.x4 then 73053750 else 53218550) else
  (if b.x6 then 65615550 else 43300950)) else
  (if b.x6 then (if b.x4 then 65084250 else 45249050) else
  (if b.x5 then 30903950 else 35331450))) else
  (if b.x3 then (if b.x4 then (if b.x6 then 77835450 else 63490350) else
  (if b.x5 then 43655150 else 48082650)) else
  (if b.x4 then 77835450 else
  (if b.x5 then 58000250 else 62427750)))) else
  (if b.x3 then (if b.x6 then (if b.x5 then (if b.x9 then 40467350 else 32497850) else
  (if b.x2 then 52864350 else 60833850)) else
  (if b.x9 then (if b.x2 then 30549750 else 38519250) else
  (if b.x5 then 18152750 else 22580250))) else
  (if b.x2 then (if b.x5 then (if b.x8 then 32497850 else 45249050) else
  (if b.x8 then 36925350 else 49676550)) else
  (if b.x8 then (if b.x9 then 52864350 else 44894850) else 57646050)))) else
  (if b.x2 then (if b.x9 then (if b.x8 then (if b.x4 then (if b.x5 then 80137750 else 92534750) else
  (if b.x6 then 72699550 else 50384950)) else
  (if b.x6 then (if b.x5 then 92888950 else 105285950) else
  (if b.x4 then 82971350 else 63136150))) else
  (if b.x3 then (if b.x5 then (if b.x6 then 84919450 else 70574350) else
  (if b.x4 then 75001850 else 55166650)) else
  (if b.x4 then (if b.x5 then 84919450 else 89346950) else 69511750))) else
  (if b.x3 then (if b.x6 then (if b.x4 then (if b.x8 then 100504250 else 113255450) else
  (if b.x1 then 80669050 else 67917850)) else
  (if b.x8 then (if b.x1 then 58354450 else 45603250) else
  (if b.x4 then 90940850 else 71105650))) else
  (if b.x1 then (if b.x4 then (if b.x9 then 105285950 else 97316450) else
  (if b.x9 then 85450750 else 77481250)) else
  (if b.x8 then 59948350 else
  (if b.x9 then 72699550 else 64730050)))))) else
  (if b.x7 then (if b.x2 then (if b.x3 then (if b.x1 then (if b.x8 then (if b.x9 then 87398850 else 79429350) else 92180550) else
  (if b.x4 then (if b.x9 then 74647650 else 66678150) else
  (if b.x9 then 54812450 else 46842950))) else
  (if b.x6 then (if b.x8 then (if b.x4 then 81023250 else 61188050) else
  (if b.x1 then 106525650 else 93774450)) else
  (if b.x4 then (if b.x1 then 92180550 else 79429350) else
  (if b.x8 then 46842950 else 59594150)))) else
  (if b.x9 then (if b.x3 then (if b.x4 then 82617150 else
  (if b.x5 then 62781950 else 75178950)) else
  (if b.x5 then (if b.x4 then 96962250 else 77127050) else
  (if b.x6 then 89524050 else 75178950))) else
  (if b.x8 then (if b.x6 then (if b.x4 then 88992750 else 69157550) else
  (if b.x5 then 54812450 else 67209450)) else
  (if b.x4 then (if b.x6 then 101743950 else 87398850) else
  (if b.x5 then 67563650 else 79960650))))) else
  (if b.x1 then (if b.x3 then (if b.x2 then (if b.x8 then 94482850 else
  (if b.x9 then 107234050 else 99264550)) else
  (if b.x5 then (if b.x8 then 102452350 else 115203550) else
  (if b.x8 then 114849350 else 127600550))) else
  (if b.x6 then (if b.x9 then (if b.x5 then 129548650 else 141945650) else
  (if b.x2 then 113609650 else 121579150)) else
  (if b.x5 then (if b.x2 then 99264550 else 107234050) else
  (if b.x9 then 127600550 else 119631050)))) else
  (if b.x8 then (if b.x3 then (if b.x4 then (if b.x5 then 89701150 else 102098150) else 82262950) else
  (if b.x4 then (if b.x5 then 104046250 else 116443250) else
  (if b.x6 then 96608050 else 82262950))) else
  (if b.x9 then (if b.x6 then (if b.x5 then 116797450 else 129194450) else
  (if b.x4 then 114849350 else 95014150)) else
  (if b.x5 then (if b.x6 then 108827950 else 94482850) else
  (if b.x4 then 106879850 else 87044650)))))))
def off4254 (b : Bits) : ℕ :=
  (if b.x0 then (if b.x7 then (if b.x1 then (if b.x8 then (if b.x9 then (if b.x5 then (if b.x4 then 904 else 792) else 792) else
  (if b.x6 then (if b.x4 then 859 else 747) else 747)) else
  (if b.x3 then (if b.x4 then 859 else 747) else
  (if b.x4 then 859 else 747))) else
  (if b.x3 then (if b.x6 then (if b.x5 then (if b.x9 then 720 else 675) else
  (if b.x2 then 720 else 765)) else
  (if b.x9 then (if b.x2 then 720 else 765) else 675)) else
  (if b.x2 then 675 else
  (if b.x8 then (if b.x9 then 765 else 720) else 720)))) else
  (if b.x2 then (if b.x9 then (if b.x8 then (if b.x4 then 944 else 832) else
  (if b.x6 then 944 else
  (if b.x4 then 944 else 832))) else
  (if b.x3 then (if b.x5 then 899 else
  (if b.x4 then 899 else 787)) else
  (if b.x4 then 899 else 787))) else
  (if b.x3 then (if b.x6 then (if b.x4 then 989 else
  (if b.x1 then 877 else 805)) else
  (if b.x8 then (if b.x1 then 877 else 805) else
  (if b.x4 then 989 else 877))) else
  (if b.x1 then (if b.x4 then (if b.x9 then 989 else 944) else
  (if b.x9 then 877 else 832)) else
  (if b.x8 then 805 else
  (if b.x9 then 805 else 760)))))) else
  (if b.x7 then (if b.x2 then (if b.x3 then (if b.x1 then (if b.x8 then (if b.x9 then 904 else 859) else 859) else
  (if b.x4 then (if b.x9 then 832 else 787) else
  (if b.x9 then 720 else 675))) else
  (if b.x6 then (if b.x8 then (if b.x4 then 787 else 675) else
  (if b.x1 then 859 else 787)) else
  (if b.x4 then (if b.x1 then 859 else 787) else 675))) else
  (if b.x9 then (if b.x3 then (if b.x4 then 877 else 765) else
  (if b.x5 then (if b.x4 then 877 else 765) else 765)) else
  (if b.x8 then (if b.x6 then (if b.x4 then 832 else 720) else 720) else
  (if b.x4 then 832 else 720)))) else
  (if b.x1 then (if b.x3 then (if b.x2 then (if b.x8 then 944 else
  (if b.x9 then 944 else 899)) else 989) else
  (if b.x6 then (if b.x9 then 989 else
  (if b.x2 then 899 else 944)) else
  (if b.x5 then (if b.x2 then 899 else 944) else
  (if b.x9 then 989 else 944)))) else
  (if b.x8 then (if b.x3 then (if b.x4 then 917 else 805) else
  (if b.x4 then 917 else 805)) else
  (if b.x9 then (if b.x6 then 917 else
  (if b.x4 then 917 else 805)) else
  (if b.x5 then 872 else
  (if b.x4 then 872 else 760)))))))
def on42534 (b : Bits) : ℕ :=
  (if b.x0 then (if b.x7 then (if b.x1 then (if b.x8 then (if b.x9 then (if b.x5 then (if b.x4 then 68336772 else 58274916) else
  (if b.x6 then 68057276 else 50449028)) else
  (if b.x6 then (if b.x4 then 62048112 else 51986256) else
  (if b.x5 then 40666668 else 44160368))) else
  (if b.x3 then (if b.x4 then (if b.x6 then 51986256 else 40666668) else
  (if b.x5 then 30604812 else 34098512)) else
  (if b.x4 then 40666668 else
  (if b.x5 then 30604812 else 34098512)))) else
  (if b.x3 then (if b.x6 then (if b.x5 then (if b.x9 then 58274916 else 51986256) else
  (if b.x2 then 68057276 else 74345936)) else
  (if b.x9 then (if b.x2 then 50449028 else 56737688) else
  (if b.x5 then 40666668 else 44160368))) else
  (if b.x2 then (if b.x5 then (if b.x8 then 40666668 else 30604812) else
  (if b.x8 then 44160368 else 34098512)) else
  (if b.x8 then (if b.x9 then 56737688 else 50449028) else 40387172)))) else
  (if b.x2 then (if b.x9 then (if b.x8 then (if b.x4 then (if b.x5 then 73926692 else 83709052) else
  (if b.x6 then 73647196 else 56038948)) else
  (if b.x6 then (if b.x5 then 63864836 else 73647196) else
  (if b.x4 then 56038948 else 45977092))) else
  (if b.x3 then (if b.x5 then (if b.x6 then 57576176 else 46256588) else
  (if b.x4 then 49750288 else 39688432)) else
  (if b.x4 then (if b.x5 then 46256588 else 49750288) else 39688432))) else
  (if b.x3 then (if b.x6 then (if b.x4 then (if b.x8 then 89997712 else 79935856) else 79935856) else
  (if b.x8 then 62327608 else
  (if b.x4 then 62327608 else 52265752))) else
  (if b.x1 then (if b.x4 then (if b.x9 then 62327608 else 56038948) else
  (if b.x9 then 52265752 else 45977092)) else
  (if b.x8 then 62327608 else
  (if b.x9 then 52265752 else 45977092)))))) else
  (if b.x7 then (if b.x2 then (if b.x3 then (if b.x1 then (if b.x8 then (if b.x9 then 79656360 else 73367700) else 63305844) else
  (if b.x4 then (if b.x9 then 79656360 else 73367700) else
  (if b.x9 then 69594504 else 63305844))) else
  (if b.x6 then (if b.x8 then (if b.x4 then 73367700 else 63305844) else 63305844) else
  (if b.x4 then 51986256 else
  (if b.x8 then 51986256 else 41924400)))) else
  (if b.x9 then (if b.x3 then (if b.x4 then 85945020 else
  (if b.x5 then 75883164 else 85665524)) else
  (if b.x5 then (if b.x4 then 85945020 else 75883164) else
  (if b.x6 then 85665524 else 74345936))) else
  (if b.x8 then (if b.x6 then (if b.x4 then 79656360 else 69594504) else
  (if b.x5 then 58274916 else 68057276)) else
  (if b.x4 then (if b.x6 then 69594504 else 58274916) else
  (if b.x5 then 48213060 else 57995420))))) else
  (if b.x1 then (if b.x3 then (if b.x2 then (if b.x8 then 85246280 else
  (if b.x9 then 75184424 else 68895764)) else
  (if b.x5 then (if b.x8 then 91534940 else 81473084) else
  (if b.x8 then 101317300 else 91255444))) else
  (if b.x6 then (if b.x9 then (if b.x5 then 81473084 else 91255444) else
  (if b.x2 then 68895764 else 75184424)) else
  (if b.x5 then (if b.x2 then 57576176 else 63864836) else
  (if b.x9 then 79935856 else 73647196)))) else
  (if b.x8 then (if b.x3 then (if b.x4 then (if b.x5 then 91534940 else 101317300) else 91255444) else
  (if b.x4 then (if b.x5 then 91534940 else 101317300) else
  (if b.x6 then 91255444 else 79935856))) else
  (if b.x9 then (if b.x6 then (if b.x5 then 81473084 else 91255444) else
  (if b.x4 then 79935856 else 69874000)) else
  (if b.x5 then (if b.x6 then 75184424 else 63864836) else
  (if b.x4 then 73647196 else 63585340)))))))
def off42534 (b : Bits) : ℕ :=
  (if b.x0 then (if b.x7 then (if b.x1 then (if b.x8 then (if b.x9 then 1016 else 971) else 899) else
  (if b.x3 then (if b.x6 then (if b.x5 then (if b.x9 then 1016 else 971) else
  (if b.x2 then 1016 else 1061)) else
  (if b.x9 then (if b.x2 then 1016 else 1061) else 971)) else
  (if b.x2 then (if b.x5 then (if b.x8 then 971 else 899) else
  (if b.x8 then 971 else 899)) else
  (if b.x8 then (if b.x9 then 1061 else 1016) else 944)))) else
  (if b.x2 then (if b.x9 then (if b.x8 then 1016 else 944) else 899) else
  (if b.x3 then (if b.x6 then (if b.x4 then (if b.x8 then 1061 else 989) else 1061) else
  (if b.x8 then 1061 else 989)) else
  (if b.x1 then (if b.x4 then (if b.x9 then 989 else 944) else
  (if b.x9 then 989 else 944)) else
  (if b.x8 then 1061 else
  (if b.x9 then 989 else 944)))))) else
  (if b.x7 then (if b.x2 then (if b.x3 then (if b.x1 then (if b.x8 then (if b.x9 then 1016 else 971) else 899) else
  (if b.x4 then (if b.x9 then 1016 else 971) else
  (if b.x9 then 1016 else 971))) else
  (if b.x6 then (if b.x8 then 971 else 899) else
  (if b.x4 then 899 else
  (if b.x8 then 971 else 899)))) else
  (if b.x9 then 1061 else
  (if b.x8 then 1016 else 944))) else
  (if b.x1 then (if b.x3 then (if b.x2 then (if b.x8 then 1056 else
  (if b.x9 then 984 else 939)) else
  (if b.x5 then (if b.x8 then 1061 else 989) else
  (if b.x8 then 1061 else 989))) else
  (if b.x6 then (if b.x9 then 989 else
  (if b.x2 then 939 else 944)) else
  (if b.x5 then (if b.x2 then 939 else 944) else
  (if b.x9 then 989 else 944)))) else
  (if b.x8 then 1061 else
  (if b.x9 then 989 else 944)))))
def localTest (b : Bits) : Bool :=
  decide (on4 b ≤ 1953000 * rank4 b + 799400 * distance b b41235 + on43 b + on42 b) &&
  decide (off4 b ≤ distance b12345 b + rank4 b) &&
  decide (on43 b ≤ 113540 * rank3 b + 56770 * distance b b12345 + 56770 * distance b b34125) &&
  decide (off43 b ≤ off4 b + rank3 b) &&
  decide (on42 b ≤ 1040060 * rank2 b + on425 b) &&
  decide (off42 b ≤ off4 b + rank2 b) &&
  decide (on425 b ≤ 1040060 * rank5 b + 227010 * distance b b51234 + on4253 b + on4254 b) &&
  decide (off425 b ≤ off42 b + rank5 b) &&
  decide (on4253 b ≤ 635950 * rank3 b + 293020 * distance b b13524 + 54096 * distance b b21345 + 149086 * distance b b23451 + on42534 b) &&
  decide (off4253 b ≤ off425 b + rank3 b) &&
  decide (on4254 b ≤ 177100 * rank4 b + 145475 * distance b b24513 + 31625 * distance b b45123) &&
  decide (off4254 b ≤ off425 b + rank4 b) &&
  decide (on42534 b ≤ 139748 * rank4 b + 69874 * distance b b23451 + 44919 * distance b b24135 + 24955 * distance b b41352) &&
  decide (off42534 b ≤ off4253 b + rank4 b)
def edgeTest (a b : Bits) (d : ℕ) : Bool :=
  decide (on4 a ≤ 1953000 * d + on4 b) &&
  decide (off4 b ≤ off4 a + d) &&
  decide (on43 a ≤ 113540 * d + on43 b) &&
  decide (off43 b ≤ off43 a + d) &&
  decide (on42 a ≤ 1040060 * d + on42 b) &&
  decide (off42 b ≤ off42 a + d) &&
  decide (on425 a ≤ 1040060 * d + on425 b) &&
  decide (off425 b ≤ off425 a + d) &&
  decide (on4253 a ≤ 635950 * d + on4253 b) &&
  decide (off4253 b ≤ off4253 a + d) &&
  decide (on4254 a ≤ 177100 * d + on4254 b) &&
  decide (off4254 b ≤ off4254 a + d) &&
  decide (on42534 a ≤ 139748 * d + on42534 b) &&
  decide (off42534 b ≤ off42534 a + d)
def swap0 (b : Bits) := {b with x0 := !b.x0}
def swap1 (b : Bits) := {b with x1 := !b.x1}
def swap2 (b : Bits) := {b with x2 := !b.x2}
def swap3 (b : Bits) := {b with x3 := !b.x3}
def swap4 (b : Bits) := {b with x4 := !b.x4}
def swap5 (b : Bits) := {b with x5 := !b.x5}
def swap6 (b : Bits) := {b with x6 := !b.x6}
def swap7 (b : Bits) := {b with x7 := !b.x7}
def swap8 (b : Bits) := {b with x8 := !b.x8}
def swap9 (b : Bits) := {b with x9 := !b.x9}
def test (b : Bits) : Bool := !b.valid || (localTest b &&
  (!(swap0 b).valid || edgeTest b (swap0 b) 126) &&
  (!(swap1 b).valid || edgeTest b (swap1 b) 72) &&
  (!(swap2 b).valid || edgeTest b (swap2 b) 45) &&
  (!(swap3 b).valid || edgeTest b (swap3 b) 81) &&
  (!(swap4 b).valid || edgeTest b (swap4 b) 112) &&
  (!(swap5 b).valid || edgeTest b (swap5 b) 70) &&
  (!(swap6 b).valid || edgeTest b (swap6 b) 126) &&
  (!(swap7 b).valid || edgeTest b (swap7 b) 40) &&
  (!(swap8 b).valid || edgeTest b (swap8 b) 72) &&
  (!(swap9 b).valid || edgeTest b (swap9 b) 45))

def twice (f : Bool → Bool) := f true && f false
theorem twice_ok {f : Bool → Bool} (h : twice f = true) (a : Bool) : f a = true := by
  cases a
  · exact (Bool.and_eq_true _ _ |>.mp h).2
  · exact (Bool.and_eq_true _ _ |>.mp h).1
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
theorem checked : twice (fun a0 => twice (fun a1 => twice (fun a2 => twice (fun a3 => twice (fun a4 => twice (fun a5 => twice (fun a6 => twice (fun a7 => twice (fun a8 => twice (fun a9 => test ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩)))))))))) = true := by decide +kernel
theorem test_ok (b : Bits) : test b = true := by
  cases b with
  | mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => exact twice_ok (twice_ok (twice_ok (twice_ok (twice_ok (twice_ok (twice_ok (twice_ok (twice_ok (twice_ok (checked) a0) a1) a2) a3) a4) a5) a6) a7) a8) a9
