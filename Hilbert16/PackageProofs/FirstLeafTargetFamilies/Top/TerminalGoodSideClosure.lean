import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# The ordinary range on the closed terminal good side

The two signed root rooms cover the lower boundary while the final
collar covers the good contour. No ordinary range is extended by closure
without locating an actual open room.
Source: 03-separation.tex:1065–1166,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {m k : ℕ} {F : FlagSignature m k}

private theorem leaf_terminalRootLower_le {P : FreePath F} (geometry : AngularGeometry P)
    (sign : Bool) (p j : Fin m) (hjp : j ≤ p) {u : ℝ}
    (hu : geometry.commonStart < u) :
    (geometry.room sign ⟨0, by omega⟩).lower u ≤
      (geometry.room sign j).lower u := by
  let root : Fin m := ⟨0, by omega⟩
  have hkey : ∀ n : ℕ, ∀ (hn : n ≤ p.val),
      (geometry.room sign root).lower u ≤
        (geometry.room sign ⟨n, lt_of_le_of_lt hn p.isLt⟩).lower u := by
    intro n hn
    induction n with
    | zero =>
        have heq : (⟨0, lt_of_le_of_lt hn p.isLt⟩ : Fin m) = root := Fin.ext rfl
        rw [heq]
    | succ n ih =>
        have hprevBound : n ≤ p.val := by omega
        have hprev := ih hprevBound
        let prev : Fin m := ⟨n, lt_of_le_of_lt hprevBound p.isLt⟩
        let cur : Fin m := ⟨n + 1, lt_of_le_of_lt hn p.isLt⟩
        have hstart : (geometry.room sign prev).start < u := by
          rw [geometry.common_start]
          exact hu
        have henter := geometry.entering_boundary sign cur (by simp [cur]) u hu
        have hprevEq : (⟨cur.val - 1, by omega⟩ : Fin m) = prev := by
          apply Fin.ext
          simp [cur, prev]
        rw [hprevEq] at henter
        have hord := (geometry.room sign prev).ordered u hstart
        calc
          (geometry.room sign root).lower u ≤ (geometry.room sign prev).lower u := hprev
          _ ≤ (geometry.room sign prev).good u -
              (geometry.room sign prev).collarWidth u := hord.1.le
          _ = (geometry.room sign cur).lower u := henter.symm
  have hjval : j.val ≤ p.val := hjp
  have hresult := hkey j.val hjval
  have hindex : (⟨j.val, lt_of_le_of_lt hjval p.isLt⟩ : Fin m) = j := Fin.ext rfl
  simpa [hindex] using hresult

theorem leaf_terminal_good_side_closure_mem_room {P : FreePath F}
    (geometry : AngularGeometry P) (p : Fin m) (sign : Bool) {z : ℂ}
    (hstart : geometry.commonStart < z.re)
    (hz : z ∈ closure (terminalCoupledDomain geometry sign p ∩
      {w | signedHeight sign w < (geometry.room sign p).good w.re})) :
    ∃ s j, z ∈ (geometry.room s j).domain := by
  let root : Fin m := ⟨0, p.pos⟩
  have hheight : Continuous (fun w : ℂ => signedHeight sign w) := by
    unfold signedHeight
    cases sign <;> fun_prop
  have hsubLower : ∀ w ∈ terminalCoupledDomain geometry sign p ∩
      {w | signedHeight sign w < (geometry.room sign p).good w.re},
      (geometry.room sign root).lower w.re < signedHeight sign w := by
    intro w hw
    obtain ⟨j, hjp, hroom, -⟩ := hw.1.1
    have hstartW : geometry.commonStart < w.re := by
      rw [← geometry.common_start sign j]
      exact hroom.1
    have hlower := leaf_terminalRootLower_le geometry sign p j hjp hstartW
    exact hlower.trans_lt hroom.2.1
  have hlower : (geometry.room sign root).lower z.re ≤ signedHeight sign z :=
    closure_lt_subset_le
      ((geometry.room sign root).continuous_lower.comp Complex.continuous_re) hheight
      (closure_mono hsubLower hz)
  have hsubGood : ∀ w ∈ terminalCoupledDomain geometry sign p ∩
      {w | signedHeight sign w < (geometry.room sign p).good w.re},
      signedHeight sign w < (geometry.room sign p).good w.re := fun _ hw => hw.2
  have hgood : signedHeight sign z ≤ (geometry.room sign p).good z.re :=
    closure_lt_subset_le hheight
      ((geometry.room sign p).continuous_good.comp Complex.continuous_re)
      (closure_mono hsubGood hz)
  have hroomStart (s : Bool) (j : Fin m) : (geometry.room s j).start < z.re := by
    rw [geometry.common_start]
    exact hstart
  by_cases hgoodEq : signedHeight sign z = (geometry.room sign p).good z.re
  · refine ⟨sign, p, ?_⟩
    change (geometry.room sign p).start < z.re ∧
      (geometry.room sign p).lower z.re < signedHeight sign z ∧
      signedHeight sign z < (geometry.room sign p).upper z.re
    have hord := (geometry.room sign p).ordered z.re (hroomStart sign p)
    have hcw := (geometry.room sign p).collar_positive z.re (hroomStart sign p)
    have hsw := (geometry.room sign p).side_positive z.re (hroomStart sign p)
    refine ⟨hroomStart sign p, ?_, ?_⟩
    · rw [hgoodEq]
      linarith [hord.1]
    · rw [hgoodEq]
      linarith [hord.2.1, hord.2.2, hcw, hsw]
  · have hgood' : signedHeight sign z < (geometry.room sign p).good z.re :=
      lt_of_le_of_ne hgood hgoodEq
    by_cases hlowerEq : (geometry.room sign root).lower z.re = signedHeight sign z
    · have hroot := geometry.root_ray root (by simp [root]) sign z.re
        (hroomStart sign root)
      have hrootNeg : (geometry.room sign root).lower z.re < 0 := by
        simpa [signedHeight, lateralSign] using hroot.2.1
      have hnegative : 0 < -signedHeight sign z := by
        rw [← hlowerEq]
        linarith
      have hotherRoot := geometry.root_ray root (by simp [root]) (!sign) z.re
        (hroomStart (!sign) root)
      have hotherRootNeg : (geometry.room (!sign) root).lower z.re < 0 := by
        simpa [signedHeight, lateralSign] using hotherRoot.2.1
      have hsign : signedHeight (!sign) z = -signedHeight sign z := by
        cases sign <;> simp [signedHeight, lateralSign]
      have hfirst := geometry.first_lower root (by simp [root]) sign z.re hstart
      have hotherOrdered := (geometry.room (!sign) root).ordered z.re
        (hroomStart (!sign) root)
      have hotherCollar := (geometry.room (!sign) root).collar_positive z.re
        (hroomStart (!sign) root)
      have hotherSide := (geometry.room (!sign) root).side_positive z.re
        (hroomStart (!sign) root)
      have hgoodUpper : (geometry.room (!sign) root).good z.re <
          (geometry.room (!sign) root).upper z.re := by
        linarith [hotherOrdered.2.1, hotherOrdered.2.2, hotherCollar, hotherSide]
      refine ⟨!sign, root, ?_⟩
      change (geometry.room (!sign) root).start < z.re ∧
        (geometry.room (!sign) root).lower z.re < signedHeight (!sign) z ∧
        signedHeight (!sign) z < (geometry.room (!sign) root).upper z.re
      rw [hsign, ← hlowerEq]
      refine ⟨hroomStart (!sign) root, ?_, ?_⟩
      · linarith
      · exact hfirst.trans_lt hgoodUpper
    · have hlower' : (geometry.room sign root).lower z.re < signedHeight sign z :=
        lt_of_le_of_ne hlower hlowerEq
      let bands : Finset (Fin m) := (Finset.Iic p).filter
        (fun j => (geometry.room sign j).lower z.re < signedHeight sign z)
      have hrootLe : root ≤ p := by
        change 0 ≤ p.val
        exact Nat.zero_le _
      have hrootMem : root ∈ bands := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_Iic.mpr hrootLe, hlower'⟩
      have hbandsNonempty : bands.Nonempty := ⟨root, hrootMem⟩
      let j := bands.max' hbandsNonempty
      have hjMem : j ∈ bands := Finset.max'_mem bands hbandsNonempty
      have hjle : j ≤ p := Finset.mem_Iic.mp (Finset.mem_filter.mp hjMem).1
      have hjlower : (geometry.room sign j).lower z.re < signedHeight sign z :=
        (Finset.mem_filter.mp hjMem).2
      have hmax : ∀ l, l ∈ bands → l ≤ j := fun l hl => Finset.le_max' bands l hl
      have hstartJ : (geometry.room sign j).start < z.re := by
        rw [geometry.common_start]
        exact hstart
      have hupperJ : signedHeight sign z < (geometry.room sign j).upper z.re := by
        by_cases hjp : j = p
        ·
          have hroom := (geometry.room sign p).ordered z.re (hroomStart sign p)
          have hcollar := (geometry.room sign p).collar_positive z.re (hroomStart sign p)
          have hside := (geometry.room sign p).side_positive z.re (hroomStart sign p)
          have hgoodUpper : (geometry.room sign p).good z.re <
              (geometry.room sign p).upper z.re := by
            linarith [hroom.2.1, hroom.2.2, hcollar, hside]
          rw [hjp]
          exact hgood'.trans hgoodUpper
        · have hjlt : j < p := lt_of_le_of_ne hjle hjp
          have hstartPrev : (geometry.room sign j).start < z.re := hroomStart sign j
          have hroom := (geometry.room sign j).ordered z.re hstartPrev
          have hcollar := (geometry.room sign j).collar_positive z.re hstartPrev
          have hside := (geometry.room sign j).side_positive z.re hstartPrev
          let next : Fin m := ⟨j.val + 1, by omega⟩
          have hnextVal : next.val = j.val + 1 := rfl
          have hnextLe : next ≤ p := by
            change j.val + 1 ≤ p.val
            omega
          have hnextNot : next ∉ bands := by
            intro hn
            have hnextMax := hmax next hn
            change next.val ≤ j.val at hnextMax
            omega
          have hnextLower : signedHeight sign z ≤ (geometry.room sign next).lower z.re := by
            by_contra hnot
            have hlt : (geometry.room sign next).lower z.re < signedHeight sign z := lt_of_not_ge hnot
            have hmem : next ∈ bands := Finset.mem_filter.mpr
              ⟨Finset.mem_Iic.mpr hnextLe, hlt⟩
            exact hnextNot hmem
          have henter := geometry.entering_boundary sign next (by simp [next])
            z.re hstart
          have hprevEq : (⟨next.val - 1, by omega⟩ : Fin m) = j := by
            apply Fin.ext
            simp [next]
          rw [hprevEq] at henter
          have hgoodUpper : (geometry.room sign j).good z.re <
              (geometry.room sign j).upper z.re := by
            linarith [hroom.2.1, hroom.2.2, hcollar, hside]
          have hbelowGood : signedHeight sign z < (geometry.room sign j).good z.re := by
            rw [henter] at hnextLower
            linarith
          exact hbelowGood.trans hgoodUpper
      refine ⟨sign, j, ?_⟩
      exact ⟨hstartJ, hjlower, hupperJ⟩


/-- Closed good-side points past the terminal edge lie in an actual room,
so the original full ordinary range applies there. -/
theorem leaf_terminal_closed_ordinary_range
    {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D} {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    {G : SelectedCoupledPrefix V p ell} {earlier : EarlierTerminalZero G a}
    (I : TerminalIsolation G a last earlier) (sign : Bool) {z : ℂ}
    (hz : z ∈ closure (terminalInnerSide I sign)) (hleft : I.left < z.re) :
    I.next.test.ordinary.value z ∈ I.next.request.ordinary.larger := by
  obtain ⟨j, _, hroom, _⟩ := (I.ray_covered sign z.re hleft).1
  have hstart : I.narrowing.geometry.commonStart < z.re := by
    rw [← I.narrowing.geometry.common_start sign j]
    simpa using hroom.1
  obtain ⟨s, j, hzroom⟩ := leaf_terminal_good_side_closure_mem_room
    I.narrowing.geometry p sign hstart hz
  exact (I.next.test.room_ordinary_range (I.narrowing.domains s j hzroom)).2


end Hilbert16.PackageProofs.FirstLeafTargetFamilies
