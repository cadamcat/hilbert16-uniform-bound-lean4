import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.HistoryResidual
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
/-! # The angular intervals of a vertical residual -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.FlagContours

/-- Choose vertical joins in the actual preceding good collars. If the
sample is below the last good contour, the last join still lies strictly
below the sample, inside the overlap supplied by the preceding collar.
Each closed integration interval lies in its own band below its side.
Source: `02-flags.tex:581–619`, `03-separation.tex:115–120`,
`04-calculus.tex:839–846,856–889`. -/
theorem exists_verticalResidualCuts {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (band : Fin m) {u v : ℝ} (positive : 0 < v)
    (target : atHeight sign u v ∈ (G.room sign band).belowSide) :
    ∃ cut : ℕ → ℝ, cut 0 = 0 ∧
      (∀ a, a ≤ band.val → cut a < cut (a + 1)) ∧
      (∀ s : Fin band.val, atHeight sign u (cut (s.val + 1)) ∈
        (G.room sign (residualBand band s.castSucc)).collar) ∧
      (∀ a : Fin (band.val + 1), ∀ t ∈ Icc (cut a.val) (cut (a.val + 1)),
        atHeight sign u t ∈ (G.room sign (residualBand band a)).belowSide) ∧
      v ∈ Icc (cut band.val) (cut (band.val + 1)) := by
  let room (a : Fin (band.val + 1)) := G.room sign (residualBand band a)
  let last := Fin.last band.val
  let edge (a : Fin (band.val + 1)) := (room a).good u - (room a).collarWidth u
  have roomLast : room last = G.room sign band := rfl
  have past : G.commonStart < u := by
    simpa only [atHeight_re, G.common_start] using target.1.1
  have start (a : Fin (band.val + 1)) : (room a).start < u :=
    (G.common_start sign (residualBand band a)).trans_lt past
  have targetLow : (room last).lower u < v := by
    rw [roomLast]
    simpa only [atHeight_re, signedHeight_atHeight] using target.1.2.1
  have targetHigh : v ≤ (room last).side u := by
    rw [roomLast]
    simpa only [atHeight_re, signedHeight_atHeight] using target.2
  have edgeGood (a : Fin (band.val + 1)) : edge a < (room a).good u :=
    sub_lt_self _ ((room a).collar_positive u (start a))
  have edgePositive (a : Fin (band.val + 1)) : 0 < edge a := by
    obtain ⟨good, width⟩ := (room a).collar_small u (start a)
    dsimp [edge]
    linarith
  have goodSide (a : Fin (band.val + 1)) : (room a).good u < (room a).side u := by
    have order := ((room a).ordered u (start a)).2.1
    linarith [(room a).collar_positive u (start a), (room a).side_positive u (start a)]
  have goodEdge (s : Fin band.val) : (room s.castSucc).good u < edge s.succ := by
    have nested : (room s.castSucc).side u + (room s.castSucc).sideWidth u < edge s.succ :=
      G.contours_nested sign (residualBand band s.castSucc) (residualBand band s.succ).isLt u past
    linarith [goodSide s.castSucc, (room s.castSucc).side_positive u (start s.castSucc)]
  have increasing : StrictMono edge := Fin.strictMono_iff_lt_succ.mpr fun s =>
    (edgeGood s.castSucc).trans (goodEdge s)
  have entering (s : Fin band.val) : (room s.succ).lower u = edge s.castSucc := by
    have h := G.entering_boundary sign (residualBand band s.succ) (by change 0 < s.val + 1; omega) u past
    simpa only [room, edge, residualBand, Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel] using h
  have beforeTarget (s : Fin band.val) : edge s.castSucc < v := by
    let p : Fin band.val := ⟨band.val - 1, by have := s.isLt; omega⟩
    have lastEq : p.succ = last := Fin.ext (by dsimp [p, last]; have := s.isLt; omega)
    have lePrev : s.castSucc ≤ p.castSucc := by change s.val ≤ band.val - 1; have := s.isLt; omega
    calc
      _ ≤ edge p.castSucc := increasing.monotone lePrev
      _ = (room p.succ).lower u := (entering p).symm
      _ = (room last).lower u := by rw [lastEq]
      _ < v := targetLow
  let join (s : Fin band.val) := min ((room s.castSucc).good u) ((edge s.castSucc + v) / 2)
  have joinEdge (s : Fin band.val) : edge s.castSucc < join s :=
    lt_min (edgeGood s.castSucc) (by linarith [beforeTarget s])
  have joinGood (s : Fin band.val) : join s ≤ (room s.castSucc).good u := min_le_left _ _
  have joinTarget (s : Fin band.val) : join s < v :=
    (min_le_right _ _).trans_lt (by linarith [beforeTarget s])
  let cut (a : ℕ) : ℝ :=
    if hzero : a = 0 then 0
    else if hle : a ≤ band.val then join ⟨a - 1, by omega⟩
    else (room last).side u
  have zero : cut 0 = 0 := by simp [cut]
  have atJoin (s : Fin band.val) : cut (s.val + 1) = join s := by
    simp [cut, Nat.succ_le_of_lt s.isLt]
  have atSide : cut (band.val + 1) = (room last).side u := by simp [cut]
  have left (a : Fin (band.val + 1)) :
      (room a).lower u < cut a.val ∧ cut a.val < edge a ∧ cut a.val < v := by
    by_cases h : a.val = 0
    · have ray := G.root_ray (residualBand band a) h sign u (start a)
      have lower : (room a).lower u < 0 := by
        simpa [signedHeight] using ray.2.1
      rw [h, zero]
      exact ⟨lower, edgePositive a, positive⟩
    · let s : Fin band.val := ⟨a.val - 1, by have := a.isLt; omega⟩
      have succEq : s.succ = a := Fin.ext (by dsimp [s]; omega)
      rw [← succEq, Fin.val_succ, atJoin]
      exact ⟨(entering s).trans_lt (joinEdge s), (joinGood s).trans_lt (goodEdge s), joinTarget s⟩
  have right (a : Fin (band.val + 1)) :
      cut a.val < cut (a.val + 1) ∧ cut (a.val + 1) ≤ (room a).side u := by
    by_cases h : a.val < band.val
    · let s : Fin band.val := ⟨a.val, h⟩
      have castEq : s.castSucc = a := Fin.ext rfl
      rw [← castEq, Fin.val_castSucc, atJoin]
      exact ⟨(left s.castSucc).2.1.trans (joinEdge s), (joinGood s).trans (goodSide _).le⟩
    · have eq : a = last := Fin.ext (by dsimp [last]; have := a.isLt; omega)
      subst a
      change cut band.val < cut (band.val + 1) ∧ cut (band.val + 1) ≤ (room last).side u
      rw [atSide]
      exact ⟨(left last).2.2.trans_le targetHigh, le_rfl⟩
  have admitted (a : Fin (band.val + 1)) (t : ℝ)
      (lo : (room a).lower u < t) (hi : t ≤ (room a).side u) :
      atHeight sign u t ∈ (room a).domain := by
    have out := ((room a).ordered u (start a)).2.2
    have margin := (room a).side_positive u (start a)
    have upper : t < (room a).upper u := by linarith
    simpa only [BandRoom.domain, mem_setOf_eq, atHeight_re, signedHeight_atHeight] using
      And.intro (start a) (And.intro lo upper)
  refine ⟨cut, zero, fun a ha => (right ⟨a, Nat.lt_succ_of_le ha⟩).1, ?_, ?_, ?_⟩
  · intro s
    rw [atJoin]
    have lo : (room s.castSucc).lower u < join s :=
      ((room s.castSucc).ordered u (start _)).1.trans (joinEdge s)
    have hi := (joinGood s).trans (goodSide _).le
    refine ⟨admitted s.castSucc _ lo hi, ?_⟩
    rw [atHeight_re, signedHeight_atHeight, abs_lt]
    have lower := joinEdge s
    change (room s.castSucc).good u - (room s.castSucc).collarWidth u < join s at lower
    constructor
    · linarith
    · linarith [joinGood s, (room s.castSucc).collar_positive u (start _)]
  · intro a t ht
    have hi := ht.2.trans (right a).2
    exact ⟨admitted a t ((left a).1.trans_le ht.1) hi,
      by simpa only [atHeight_re, signedHeight_atHeight] using hi⟩
  · rw [atSide]
    exact ⟨(left last).2.2.le, targetHigh⟩

#print axioms exists_verticalResidualCuts

end Hilbert16.CleanRoom
