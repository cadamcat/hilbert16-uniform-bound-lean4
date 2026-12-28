import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.TerminalIsolation.GoodDomain
/-!
# The terminal collar and the inner good domain

An open terminal point outside the last collar is below both last good
contours. Nested contours provide the comparison for every earlier band.
Source: 02-flags.tex:581–634; 03-separation.tex:450–481,1065–1147.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

theorem terminal_good_le {P : FreePath F} (geometry : AngularGeometry P)
    {sign : Bool} {j q : Fin m} {u : ℝ} (hjq : j.val ≤ q.val)
    (hu : geometry.commonStart < u) :
    (geometry.room sign j).good u ≤ (geometry.room sign q).good u := by
  suffices ∀ (q' : Fin m) (n : ℕ), q'.val = j.val + n →
      (geometry.room sign j).good u ≤ (geometry.room sign q').good u from
    this q (q.val - j.val) (by omega)
  intro q' n hn
  induction n generalizing q' with
  | zero =>
      have hq : q' = j := Fin.ext (by omega)
      subst hq
      exact le_rfl
  | succ n ih =>
      let prev : Fin m := ⟨q'.val - 1, by omega⟩
      have hprev_val : prev.val = q'.val - 1 := rfl
      have hprev : prev.val = j.val + n := by
        rw [hprev_val, hn]
        omega
      have hstep := ih prev hprev
      have hlt : prev.val + 1 < m := by
        rw [hprev_val]
        omega
      have hsucc_val : prev.val + 1 = q'.val := by
        rw [hprev_val]
        omega
      have hqeq : (⟨prev.val + 1, hlt⟩ : Fin m) = q' := Fin.ext hsucc_val
      have hstartPrev : (geometry.room sign prev).start < u := by
        rw [geometry.common_start]
        exact hu
      have hord := (geometry.room sign prev).ordered u hstartPrev
      have hsw := (geometry.room sign prev).side_positive u hstartPrev
      have hcwPrev := (geometry.room sign prev).collar_positive u hstartPrev
      have hcont := geometry.contours_nested sign prev hlt u hu
      rw [hqeq] at hcont
      have hstartQ : (geometry.room sign q').start < u := by
        rw [geometry.common_start]
        exact hu
      have hcw := (geometry.room sign q').collar_positive u hstartQ
      have hgood : (geometry.room sign prev).good u < (geometry.room sign q').good u := by
        have hside : (geometry.room sign prev).good u < (geometry.room sign prev).side u := by
          linarith [hord.2.1, hsw, hcwPrev]
        have hsideGood : (geometry.room sign prev).side u < (geometry.room sign q').good u := by
          linarith [hcont, hcw, hsw]
        linarith
      exact hstep.trans hgood.le

/-- Off the terminal collar, an open terminal point lies under both good contours. -/
theorem terminal_noncollar_mem_goodDomain {P : FreePath F}
    (geometry : AngularGeometry P) (p : Fin m) {sign : Bool} {z : ℂ}
    (hz : z ∈ (coupledDomain geometry sign p ∩
      {w | signedHeight sign w < (geometry.room sign p).good w.re +
        (geometry.room sign p).collarWidth w.re}))
    (hnot : z ∉ (geometry.room sign p).collar) :
    z ∈ terminalGoodDomain geometry p := by
  obtain ⟨hcoupled, hterm⟩ := hz
  obtain ⟨j, hj, hroom, hcut⟩ := hcoupled
  have hstart : geometry.commonStart < z.re := by
    rw [← geometry.common_start sign j]
    exact hroom.1
  have hsame : signedHeight sign z < (geometry.room sign p).good z.re := by
    by_cases hjp : j < p
    · have htop : signedHeight sign z < (geometry.room sign j).good z.re +
          (geometry.room sign j).collarWidth z.re := by
        rw [if_pos hjp] at hcut
        exact hcut
      have hnext_lt : j.val + 1 < m := by omega
      let next : Fin m := ⟨j.val + 1, hnext_lt⟩
      have hstartj : (geometry.room sign j).start < z.re := hroom.1
      have hord := (geometry.room sign j).ordered z.re hstartj
      have hsw := (geometry.room sign j).side_positive z.re hstartj
      have hcwj := (geometry.room sign j).collar_positive z.re hstartj
      have hcont := geometry.contours_nested sign j hnext_lt z.re hstart
      have hcw := (geometry.room sign next).collar_positive z.re
        (by rw [geometry.common_start]; exact hstart)
      have hgoodNext : (geometry.room sign j).good z.re < (geometry.room sign next).good z.re := by
        have hsideLt : (geometry.room sign j).good z.re < (geometry.room sign j).side z.re := by
          linarith [hord.2.1, hsw, hcwj]
        have hsideGood : (geometry.room sign j).side z.re <
            (geometry.room sign next).good z.re := by
          linarith [hcont, hcw, hsw]
        linarith
      have hnextVal : next.val = j.val + 1 := rfl
      have hle := terminal_good_le geometry (sign := sign) (j := next) (q := p)
        (u := z.re) (by rw [hnextVal]; exact Nat.succ_le_of_lt hjp) hstart
      linarith
    · have heq : j = p := le_antisymm hj (not_lt.mp hjp)
      have hroomp : z ∈ (geometry.room sign p).domain := by
        simpa only [heq] using hroom
      have hnotAbs : ¬ |signedHeight sign z - (geometry.room sign p).good z.re| <
          (geometry.room sign p).collarWidth z.re := by
        intro habs
        exact hnot ⟨hroomp, habs⟩
      have hge : (geometry.room sign p).collarWidth z.re ≤
          |signedHeight sign z - (geometry.room sign p).good z.re| := le_of_not_gt hnotAbs
      have hbelow : signedHeight sign z ≤ (geometry.room sign p).good z.re -
          (geometry.room sign p).collarWidth z.re := by
        by_contra hgt
        have hgt' : (geometry.room sign p).good z.re -
            (geometry.room sign p).collarWidth z.re < signedHeight sign z := not_le.mp hgt
        have htermLt : signedHeight sign z < (geometry.room sign p).good z.re +
            (geometry.room sign p).collarWidth z.re := by
          simpa only [mem_ofPred_eq] using hterm
        have habslt : |signedHeight sign z - (geometry.room sign p).good z.re| <
            (geometry.room sign p).collarWidth z.re := by
          rw [abs_lt]
          constructor
          · linarith
          · linarith
        exact (not_lt_of_ge hge) habslt
      have hcwpos := (geometry.room sign p).collar_positive z.re hroomp.1
      linarith
  refine ⟨hstart, ?_⟩
  intro s
  by_cases hs : s = sign
  · subst hs
    exact hsame
  · have hopp : s = !sign := by
      cases sign <;> cases s <;> first | rfl | exact (hs rfl).elim
    have hneg : signedHeight s z = -signedHeight sign z := by
      cases sign <;> cases s <;> first | exact (hs rfl).elim | simp [signedHeight, lateralSign]
    rw [hneg, hopp]
    by_cases hj0 : j.val = 0
    · let root : Fin m := ⟨0, lt_of_le_of_lt (Nat.zero_le p.val) p.isLt⟩
      have hrootVal : root.val = 0 := rfl
      have hroot : j = root := Fin.ext (by rw [hrootVal]; exact hj0)
      have hlow : (geometry.room sign j).lower z.re < signedHeight sign z := hroom.2.1
      have hfirst := geometry.first_lower j hj0 sign z.re hstart
      have hmono := terminal_good_le geometry (sign := !sign) (j := root) (q := p)
        (u := z.re) (by rw [hrootVal]; exact Nat.zero_le _) hstart
      rw [hroot] at hfirst hlow
      linarith
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
      have hloweq := geometry.entering_boundary sign j hjpos z.re hstart
      let prev : Fin m := ⟨j.val - 1, by omega⟩
      have hstartPrev : (geometry.room sign prev).start < z.re := by
        rw [geometry.common_start]
        exact hstart
      have hsmall := (geometry.room sign prev).collar_small z.re hstartPrev
      have hlower_pos : 0 < (geometry.room sign j).lower z.re := by
        rw [hloweq]
        have hcw : (geometry.room sign prev).collarWidth z.re <
            (geometry.room sign prev).good z.re / 4 := hsmall.2
        linarith
      have hpos : 0 < signedHeight sign z := hlower_pos.trans hroom.2.1
      have hgoodpos := ((geometry.room (!sign) p).collar_small z.re
        (by rw [geometry.common_start]; exact hstart)).1
      linarith

end Hilbert16.PackageProofs.TerminalIsolation
