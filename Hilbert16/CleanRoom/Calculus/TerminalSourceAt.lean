import Hilbert16.CleanRoom.Calculus.TerminalInputsAt
import Hilbert16.ZeroTargets.Pending.TerminalInputsSource
/-! # The uniform terminal source at an explicit margin

The uniform terminal source along a recoupled family at the last band (`exists_uniform_terminal_source`), with the
margin of its anchors past the working anchors given before the anchors: `terminalInputsMargin + 4` of the backstep and
the safe length of the request, the rate constant of the datum, the bounds of the anchor-clock values of the growth,
the source envelope and the far threshold of the coupling, and the bound of the backstep of the growth
(`exists_uniform_terminal_inputs_at`). The late members' terminal sources share one constant, one precision, one cost
exponent, one strip height, common narrowed-geometry bounds, the family's angles and one error modulus; their left
edges lie three units before the anchors.
Source: `03-separation.tex:106–112,435–500,1065–1147,1226–1238,1335–1374,1410–1427`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem packetTest_geometry_constant_eq_of_heq {R R' : PacketRequest m n k b}
    (hR : R = R') {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hT : HEq T T') : T.geometry.constant = T'.geometry.constant := by
  subst hR
  exact congrArg (fun t : PacketTest F n b R => t.geometry.constant) (eq_of_heq hT)

private theorem packetTest_geometry_commonStart_eq_of_heq {R R' : PacketRequest m n k b}
    (hR : R = R') {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hT : HEq T T') : T.geometry.commonStart = T'.geometry.commonStart := by
  subst hR
  exact congrArg (fun t : PacketTest F n b R => t.geometry.commonStart) (eq_of_heq hT)

private theorem packetTest_geometry_sideWeight_eq_of_heq {R R' : PacketRequest m n k b}
    (hR : R = R') {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hT : HEq T T') : T.geometry.sideWeight = T'.geometry.sideWeight := by
  subst hR
  exact congrArg (fun t : PacketTest F n b R => t.geometry.sideWeight) (eq_of_heq hT)

private theorem packetTest_geometry_polylogPower_eq_of_heq {R R' : PacketRequest m n k b}
    (hR : R = R') {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hT : HEq T T') : T.geometry.polylogPower = T'.geometry.polylogPower := by
  subst hR
  exact congrArg (fun t : PacketTest F n b R => t.geometry.polylogPower) (eq_of_heq hT)

private theorem packetTest_geometry_bufferPower_eq_of_heq {R R' : PacketRequest m n k b}
    (hR : R = R') {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hT : HEq T T') : T.geometry.bufferPower = T'.geometry.bufferPower := by
  subst hR
  exact congrArg (fun t : PacketTest F n b R => t.geometry.bufferPower) (eq_of_heq hT)

private theorem packetTest_geometry_epsilon_eq_of_heq {R R' : PacketRequest m n k b}
    (hR : R = R') {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hT : HEq T T') (j : Fin m) : T.geometry.epsilon j = T'.geometry.epsilon j := by
  subst hR
  exact congrArg (fun t : PacketTest F n b R => t.geometry.epsilon j) (eq_of_heq hT)

private theorem packetTest_geometry_error_eq_of_heq {R R' : PacketRequest m n k b}
    (hR : R = R') {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hT : HEq T T') (u : ℝ) :
    T.geometry.error.value u = T'.geometry.error.value u := by
  subst hR
  exact congrArg (fun t : PacketTest F n b R => t.geometry.error.value u) (eq_of_heq hT)

private theorem terminalRootLower_le {P : FreePath F} (geometry : AngularGeometry P)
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

private theorem terminalGoodSide_closure_mem_room {P : FreePath F}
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
    have hlower := terminalRootLower_le geometry sign p j hjp hstartW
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

end Hilbert16.CleanRoom
