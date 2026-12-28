import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalInputsAt
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.Pending.LateFarThreshold
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.Pending.TerminalInputsBasic
import Hilbert16.ZeroTargets.Pending.TerminalInputsSource
import Hilbert16.ZeroTargets.Pending.TerminalSourceExists
import Hilbert16.ZeroTargets.TerminalIsolation
import Hilbert16.ZeroTargets.TerminalSourceInputs
/-! # The uniform terminal source at an explicit margin

The uniform terminal source along a recoupled family at the last band (`exists_uniform_terminal_source`), with the
margin of its anchors past the working anchors given before the anchors: `terminalInputsMargin + 4` of the backstep and
the safe length of the request, the rate constant of the datum, the bounds of the anchor-clock values of the growth,
the source envelope and the far threshold of the coupling, and the bound of the backstep of the growth
(`exists_uniform_terminal_inputs_at`). The late members' terminal sources share one constant, one precision, one cost
exponent, one strip height, common narrowed-geometry bounds, the family's angles and one error modulus; their left
edges lie three units before the anchors.
Source: `03-separation.tex:106–112,435–500,1065–1147,1226–1238,1335–1374,1410–1427`. -/

set_option autoImplicit false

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

/-- Terminal sources for anchor sequences beyond a fixed margin on the recoupled family. -/
def TerminalSourcesAtMargin {D : PacketData C} {ell : Space m}
    (P : UniformPrefixFamily D (packetLastBand C) ell) (a : ℝ)
    (zero : ∀ q, EarlierTerminalZero (P.member q) a) (margin : ℝ) : Prop :=
    ∀ anchor : ℕ → ℝ,
      (∀ᶠ q in atTop, (P.source.family.test q).workingAnchor + margin ≤ anchor q) →
    ∀ Nmin : ℕ,
    ∃ (N : ℕ) (src : ∀ q, Hilbert16.ZeroTargets.TerminalIsolationSource (P.member (q + N)) a (packetLastBand_last C)
        (zero (q + N)))
      (constant precision costExponent height bound : ℝ) (polylog buffer : ℕ)
      (error : VanishingModulus),
      Nmin ≤ N ∧ 0 < constant ∧ 0 < precision ∧ 0 < costExponent ∧ 0 < height ∧ 0 < bound ∧
      (∀ q, (src q).constant ≤ constant) ∧ (∀ q, precision ≤ (src q).precision) ∧
      (∀ q, (src q).left < anchor (q + N) - 3) ∧
      (∀ q sign j z, z ∈ terminalCoupledDomain (src q).narrowing.geometry sign (packetLastBand C) →
        signedHeight sign z < ((src q).narrowing.geometry.room sign (packetLastBand C)).good z.re →
        (src q).left < z.re → ((src q).source sign j).value z ≠ 0 →
          Real.exp (costExponent * Real.exp z.re) ≤ ((src q).source sign j).cost z) ∧
      (∀ q sign z, z ∈ terminalCoupledDomain (src q).narrowing.geometry sign (packetLastBand C) →
        (src q).left < z.re → |z.im| ≤ height) ∧
      (∀ q, (src q).narrowing.geometry.constant ≤ bound ∧
        (src q).narrowing.geometry.sideWeight ≤ bound ∧
        (src q).narrowing.geometry.polylogPower ≤ polylog ∧
        (src q).narrowing.geometry.bufferPower ≤ buffer) ∧
      (∀ q j, (src q).narrowing.geometry.epsilon j = P.source.geometry.epsilon j) ∧
      (∀ q u, (src q).narrowing.geometry.commonStart < u →
        (src q).narrowing.geometry.error.value u ≤ error.value u) ∧
      (∀ q sign z, z ∈ closure (terminalCoupledDomain (src q).narrowing.geometry sign
          (packetLastBand C) ∩ {z | signedHeight sign z <
            ((src q).narrowing.geometry.room sign (packetLastBand C)).good z.re}) →
        (src q).left < z.re →
          (P.member (q + N)).test.ordinary.value z ∈ P.request.ordinary.larger) ∧
      (∀ q, ((anchor (q + N) : ℝ) : ℂ) ∈
        coupledInterior (P.member (q + N)).test.geometry true C.firstBand (packetLastBand C)) ∧
      (∀ q sign z, z ∈ terminalCoupledDomain (src q).narrowing.geometry sign (packetLastBand C) →
        (P.member (q + N)).test.InWindow (P.member (q + N)).coupled.bounds.threshold z.re)

/-- A longer margin can use the sources at the shorter margin. -/
theorem TerminalSourcesAtMargin.mono {D : PacketData C} {ell : Space m}
    {P : UniformPrefixFamily D (packetLastBand C) ell} {a : ℝ}
    {zero : ∀ q, EarlierTerminalZero (P.member q) a} {margin margin' : ℝ}
    (source : TerminalSourcesAtMargin P a zero margin) (le : margin ≤ margin') :
    TerminalSourcesAtMargin P a zero margin' := by
  intro anchor eventuallyPast
  apply source anchor
  filter_upwards [eventuallyPast] with q past
  linarith

/-- The uniform terminal source along a recoupled family at the last band, with its left edges three units before an
anchor sequence which lies, eventually, `terminalInputsMargin + 4` past the working anchors.
Source: 03-separation.tex:106–112,435–500,1065–1147,1226–1238,1335–1374,1410–1427. -/
theorem exists_uniform_terminal_source_at (D : PacketData C) {ell : Space m}
    (P : UniformPrefixFamily D (packetLastBand C) ell) (a : ℝ)
    (zero : ∀ q, EarlierTerminalZero (P.member q) a)
    (hroom : ∀ sign, P.request.ordinary.larger ⊆
      (C.coefficient sign (Function.update ell (packetLastBand C) a)).domain)
    (hearlier : ∀ c, c ∈ earlierChildSet C (packetLastBand C) ell a → ∀ sign t,
      t ∈ P.request.ordinary.larger →
      (C.coefficient sign (Function.update ell (packetLastBand C) c)).value t = 0)
    (huses : ∀ sign, (⟨sign, PacketLabel.child (packetLastBand C)
        (prefixCoefficients ell (packetLastBand C)) a, none, packetLastBand C, .collar⟩ :
        PacketDomainUse m) ∈ P.request.domainUses)
    (htransition : ∀ sign, ∃ budget, a < budget ∧
      (⟨sign, packetLastBand C, prefixCoefficients ell (packetLastBand C), budget⟩ :
        TransitionRequest m) ∈ P.request.transitions ∧
      ∃ K : Set (ComplexSpace n), IsCompact K ∧ P.request.ordinary.larger ⊆ K ∧
        ∀ c, (c = a ∨ c ∈ C.tree.children sign (packetLastBand C)
            (prefixCoefficients ell (packetLastBand C))) →
          c < max 0 budget + 1 →
            K ⊆ (C.coefficient sign (Function.update ell (packetLastBand C) c)).domain)
    (floor : P.source.StartFloor)
    (hfar : LateFarDominance P.source.family P.coupling.control.far.threshold)
    {vFar vGrowth vEnv wGrowth : ℝ} (growth : CoupledGrowth P.coupling.coupled)
    (hgrowthClock : ClockValuesAtMost growth.threshold vGrowth) (hgrowthBack : growth.backstep ≤ wGrowth)
    (envelope : CoupledSourceEnvelope P.coupling.coupled) (henvClock : ClockValuesAtMost envelope.far.threshold vEnv)
    (hfarClock : ClockValuesAtMost P.coupling.control.far.threshold vFar) :
    TerminalSourcesAtMargin P a zero (terminalInputsMargin P.request.backstep vFar vGrowth vEnv wGrowth
      D.uniform_forward_anchors.rateConstant P.request.safeIntervalLength + 4) := by
  intro anchor hanchor Nmin
  obtain ⟨N₀, Φ, Ψ, cost, hΨ, hcost, hinputs⟩ :=
    exists_uniform_terminal_inputs_at D P a hroom hearlier huses htransition floor hfar growth hgrowthClock
      hgrowthBack envelope henvClock hfarClock
  set Λ : ℝ := terminalInputsMargin P.request.backstep vFar vGrowth vEnv wGrowth
    D.uniform_forward_anchors.rateConstant P.request.safeIntervalLength with hΛdef
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hanchor
  let N := max Nmin (max N₀ N₁)
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN₁' : N₁ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  let inputs : ∀ q, ZeroTargets.TerminalSourceInputs (P.member (q + N)) a
      (packetLastBand_last C) := fun q => Classical.choose (hinputs (q + N) (by omega))
  have hinputFacts (q : ℕ) :
      (inputs q).fieldConstant ≤ Φ ∧ Ψ ≤ (inputs q).sourcePrecision ∧
        (inputs q).fieldLeft ≤ (P.source.family.test (q + N)).workingAnchor + Λ ∧
        (inputs q).cutoff.start ≤ (inputs q).fieldLeft ∧
        (inputs q).envelope.costConstant = cost :=
    Classical.choose_spec (hinputs (q + N) (by omega))
  let sourceExists (q : ℕ) :=
    ZeroTargets.TerminalSourceInputs.exists_terminalIsolationSource_of_inputs (inputs q)
      (zero (q + N))
  let src : ∀ q, ZeroTargets.TerminalIsolationSource (P.member (q + N)) a
      (packetLastBand_last C) (zero (q + N)) := fun q => Classical.choose (sourceExists q)
  have hsource (q : ℕ) : (src q).lastFree = (inputs q).lastFree ∧
      (src q).narrowing = (inputs q).windowNarrowing ∧ (src q).left = (inputs q).fieldLeft ∧
      (src q).constant = (inputs q).fieldConstant ∧
      (src q).precision = (inputs q).sourcePrecision :=
    Classical.choose_spec (sourceExists q)
  have htestConstant (q : ℕ) : (P.member q).test.geometry.constant =
      (P.source.family.test q).geometry.constant := by
    exact packetTest_geometry_constant_eq_of_heq (P.coupling.selection.request q)
      (P.coupling.selection.tests q)
  have htestSideWeight (q : ℕ) : (P.member q).test.geometry.sideWeight =
      (P.source.family.test q).geometry.sideWeight := by
    exact packetTest_geometry_sideWeight_eq_of_heq (P.coupling.selection.request q)
      (P.coupling.selection.tests q)
  have htestPolylog (q : ℕ) : (P.member q).test.geometry.polylogPower =
      (P.source.family.test q).geometry.polylogPower := by
    exact packetTest_geometry_polylogPower_eq_of_heq (P.coupling.selection.request q)
      (P.coupling.selection.tests q)
  have htestBuffer (q : ℕ) : (P.member q).test.geometry.bufferPower =
      (P.source.family.test q).geometry.bufferPower := by
    exact packetTest_geometry_bufferPower_eq_of_heq (P.coupling.selection.request q)
      (P.coupling.selection.tests q)
  have htestEpsilon (q : ℕ) (j : Fin m) : (P.member q).test.geometry.epsilon j =
      (P.source.family.test q).geometry.epsilon j :=
    packetTest_geometry_epsilon_eq_of_heq (P.coupling.selection.request q)
      (P.coupling.selection.tests q) j
  have htestError (q : ℕ) (u : ℝ) : (P.member q).test.geometry.error.value u =
      (P.source.family.test q).geometry.error.value u :=
    packetTest_geometry_error_eq_of_heq (P.coupling.selection.request q)
      (P.coupling.selection.tests q) u
  have hanchorTail (q : ℕ) : Λ + 4 ≤
      anchor (q + N) - (P.source.family.test (q + N)).workingAnchor := by
    have h := hN₁ (q + N) (by omega)
    linarith
  let bound := max (max 1 P.source.family.commonBound) P.source.geometry.sideWeight
  refine ⟨N, src, max Φ 1, Ψ, cost, 1, bound, P.source.geometry.polylogPower,
    P.source.geometry.bufferPower, P.source.family.geometry_error, le_max_left _ _, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_max_of_lt_right zero_lt_one
  · exact hΨ
  · exact hcost
  · norm_num
  · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
      ((le_max_left _ _).trans (le_max_left _ _))
  · intro q
    rw [(hsource q).2.2.2.1]
    exact (hinputFacts q).1.trans (le_max_left Φ 1)
  · intro q
    rw [(hsource q).2.2.2.2]
    exact (hinputFacts q).2.1
  · intro q
    have hleft := (hsource q).2.2.1
    have hbound := (hinputFacts q).2.2.1
    have hfar := hanchorTail q
    have hgap : (P.source.family.test (q + N)).workingAnchor + Λ < anchor (q + N) - 3 := by
      linarith
    rw [hleft]
    exact lt_of_le_of_lt hbound hgap
  · intro q sign j z hz hgood hleft hnonzero
    let I := inputs q
    have hleftI : I.fieldLeft < z.re := by
      rw [← (hsource q).2.2.1]
      exact hleft
    have hshiftBundle : I.envelopeShift ≤ I.shiftBundle := by
      dsimp [ZeroTargets.TerminalSourceInputs.shiftBundle]
      calc
        I.envelopeShift ≤ max (max (max I.growthShift I.farShift) I.envelopeShift)
            I.barrierShift := le_trans (le_max_right _ _) (le_max_left _ _)
        _ ≤ max (max (max (max I.growthShift I.farShift) I.envelopeShift)
            I.barrierShift) I.growth.backstep := le_max_left _ _
    have hcommonPrefix : (P.member (q + N)).test.geometry.commonStart ≤
        max (max I.leftEdge (P.member (q + N)).test.geometry.commonStart) I.correctionFloor := by
      exact (le_max_right _ _).trans (le_max_left _ _)
    have hshiftLeft : (P.member (q + N)).test.geometry.commonStart + I.envelopeShift ≤ I.fieldLeft := by
      have hinner : (P.member (q + N)).test.geometry.commonStart + I.envelopeShift ≤ I.innerShift := by
        unfold ZeroTargets.TerminalSourceInputs.innerShift
        have habs := abs_nonneg (P.member (q + N)).request.safeIntervalLength
        linarith [hcommonPrefix, hshiftBundle, I.backShift_nonneg]
      unfold ZeroTargets.TerminalSourceInputs.fieldLeft
      exact hinner.trans (le_max_right _ _)
    have hready := I.envelope_ready () z.re (hshiftLeft.trans hleftI.le)
    have hcoupled : z ∈ coupledDomain (P.member (q + N)).test.geometry sign
        (packetLastBand C) :=
      (src q).narrowing.coupled_subset sign hz.1
    have holdne : (((P.member (q + N)).coupled.packet () sign).source j).value z ≠ 0 := by
      intro holdzero
      apply hnonzero
      rw [(src q).source_value sign j z, holdzero]
      simp
    have henv := I.envelope.double_exponential () sign j z hcoupled hready holdne
    rw [(hinputFacts q).2.2.2.2] at henv
    have hcostEq : (I.oldSource sign j).cost =
        (((P.member (q + N)).coupled.packet () sign).source j).cost := by
      rfl
    calc
      Real.exp (cost * Real.exp z.re) ≤ (I.oldSource sign j).cost z := by
        simpa [hcostEq] using henv
      _ = (((P.member (q + N)).coupled.packet () sign).source j).cost z := by
        exact congrFun hcostEq z
      _ = ((src q).source sign j).cost z := by
        rw [(src q).source_cost sign j]
  · intro q sign z hz hleft
    let I := inputs q
    have hleftI : I.fieldLeft < z.re := by
      rw [← (hsource q).2.2.1]
      exact hleft
    have hstart : I.cutoff.start ≤ z.re := (hinputFacts q).2.2.2.1.trans hleftI.le
    obtain ⟨j, -, hzroom, -⟩ :=
      (src q).narrowing.coupled_subset sign hz.1
    have hready := I.cutoff.after z.re hstart
    exact hready.2.1 sign j z rfl hzroom
  · intro q
    have hconstantEq := htestConstant (q + N)
    have hsideWeightEq := htestSideWeight (q + N)
    have hpolylogEq := htestPolylog (q + N)
    have hbufferEq := htestBuffer (q + N)
    have hboundConstant :
        (P.member (q + N)).test.geometry.constant ≤ P.source.family.commonBound := by
      rw [hconstantEq]
      exact P.source.family.geometry_bound (q + N)
    have hboundSide :
        (P.member (q + N)).test.geometry.sideWeight ≤ P.source.geometry.sideWeight := by
      rw [hsideWeightEq]
      exact P.source.geometry.side_weight_bound (q + N)
    constructor
    · rw [(hsource q).2.1]
      exact hboundConstant.trans ((le_max_right _ _).trans (le_max_left _ _))
    constructor
    · rw [(hsource q).2.1]
      exact hboundSide.trans (le_max_right _ _)
    constructor
    · rw [(hsource q).2.1, show (inputs q).windowNarrowing.geometry.polylogPower =
          (P.member (q + N)).test.geometry.polylogPower from rfl, hpolylogEq]
      exact P.source.geometry.polylog_bound (q + N)
    · rw [(hsource q).2.1, show (inputs q).windowNarrowing.geometry.bufferPower =
          (P.member (q + N)).test.geometry.bufferPower from rfl, hbufferEq]
      exact P.source.geometry.buffer_bound (q + N)
  · intro q j
    have hepsilonEq := htestEpsilon (q + N) j
    rw [(hsource q).2.1, show (inputs q).windowNarrowing.geometry.epsilon j =
          (P.member (q + N)).test.geometry.epsilon j from rfl, hepsilonEq]
    exact P.source.geometry.epsilon_fixed (q + N) j
  · intro q u hu
    rw [(hsource q).2.1] at hu
    have hstart : (P.member (q + N)).test.geometry.commonStart < u :=
      ((inputs q).commonStart_le_leftEdge.trans (inputs q).leftEdge_le_fieldLeft).trans_lt hu
    rw [packetTest_geometry_commonStart_eq_of_heq (P.coupling.selection.request (q + N))
      (P.coupling.selection.tests (q + N))] at hstart
    have herrEq := htestError (q + N) u
    rw [(hsource q).2.1, show (inputs q).windowNarrowing.geometry.error.value u =
          (P.member (q + N)).test.geometry.error.value u from rfl, herrEq]
    exact P.source.family.geometry_error_bound (q + N) u
      ((P.source.family.test (q + N)).cut_lt_of_commonStart_lt hstart).le
  · intro q sign z hz hleft
    have hleftI : (inputs q).fieldLeft < z.re := by
      rw [← (hsource q).2.2.1]
      exact hleft
    have hstart : (P.member (q + N)).test.geometry.commonStart < z.re := by
      have hcommon : (P.member (q + N)).test.geometry.commonStart ≤ (inputs q).fieldLeft :=
        ((inputs q).commonStart_le_leftEdge.trans (inputs q).leftEdge_le_fieldLeft)
      exact hcommon.trans_lt hleftI
    let geom := (P.member (q + N)).test.geometry
    have hcloseNarrow : z ∈ closure (terminalCoupledDomain
        (Hilbert16.ZeroTargets.terminalNarrowGeometry geom (packetLastBand C)
          (packetLastBand_last C)) sign
          (packetLastBand C) ∩
        {w | signedHeight sign w <
          ((Hilbert16.ZeroTargets.terminalNarrowGeometry geom (packetLastBand C)
            (packetLastBand_last C)).room sign (packetLastBand C)).good w.re}) := by
      rw [(hsource q).2.1] at hz
      refine closure_mono ?_ hz
      intro w hw
      exact ⟨(((inputs q).windowDomain sign).subset hw.1).1, hw.2⟩
    have hsub : terminalCoupledDomain
          (Hilbert16.ZeroTargets.terminalNarrowGeometry geom (packetLastBand C)
            (packetLastBand_last C)) sign
            (packetLastBand C) ∩
          {w | signedHeight sign w <
            ((Hilbert16.ZeroTargets.terminalNarrowGeometry geom (packetLastBand C)
              (packetLastBand_last C)).room sign (packetLastBand C)).good w.re} ⊆
        terminalCoupledDomain geom sign (packetLastBand C) ∩
          {w | signedHeight sign w <
            (geom.room sign (packetLastBand C)).good w.re} := by
      intro w hw
      have hcoupledN : w ∈ coupledDomain
          (Hilbert16.ZeroTargets.terminalNarrowGeometry geom (packetLastBand C)
            (packetLastBand_last C)) sign (packetLastBand C) := hw.1.1
      have hcoupled : w ∈ coupledDomain geom sign (packetLastBand C) := by
        have hcoupled' := hcoupledN
        rw [Hilbert16.ZeroTargets.terminalNarrow_coupledDomain_eq geom (packetLastBand C)
          (packetLastBand_last C) sign] at hcoupled'
        exact hcoupled'
      obtain ⟨band, -, hroom, -⟩ := hcoupledN
      have hstart' : geom.commonStart < w.re := by
        have hroomStart : (geom.room sign band).start < w.re := by
          simpa only [Hilbert16.ZeroTargets.terminalNarrowGeometry,
            Hilbert16.ZeroTargets.terminalNarrowRoom_start] using hroom.1
        rw [geom.common_start sign band] at hroomStart
        exact hroomStart
      have hgoodNarrow : signedHeight sign w <
          ((Hilbert16.ZeroTargets.terminalNarrowGeometry geom (packetLastBand C)
            (packetLastBand_last C)).room sign (packetLastBand C)).good w.re := hw.2
      have hgood' : signedHeight sign w <
          (geom.room sign (packetLastBand C)).good w.re := by
        simpa only [Hilbert16.ZeroTargets.terminalNarrowGeometry,
          Hilbert16.ZeroTargets.terminalNarrowRoom_good] using hgoodNarrow
      have hcollar := (geom.room sign (packetLastBand C)).collar_positive w.re (by
        rw [geom.common_start]
        exact hstart')
      have hterminal : w ∈ terminalCoupledDomain geom sign (packetLastBand C) := by
        change w ∈ coupledDomain geom sign (packetLastBand C) ∧
          signedHeight sign w < (geom.room sign (packetLastBand C)).good w.re +
            (geom.room sign (packetLastBand C)).collarWidth w.re
        exact ⟨hcoupled, by linarith⟩
      exact ⟨hterminal, hgood'⟩
    obtain ⟨s, band, hzroom⟩ := terminalGoodSide_closure_mem_room
      geom (packetLastBand C) sign hstart
      (closure_mono hsub hcloseNarrow)
    simpa only [P.coupling.selection.request (q + N)] using
      ((P.member (q + N)).test.room_ordinary_range hzroom).2
  · intro q
    have hcommon : (P.member (q + N)).test.geometry.commonStart < anchor (q + N) := by
      have hcommonLeft : (P.member (q + N)).test.geometry.commonStart ≤ (inputs q).fieldLeft := by
        exact (inputs q).commonStart_le_leftEdge.trans (inputs q).leftEdge_le_fieldLeft
      have hbound := (hinputFacts q).2.2.1
      have hfar := hanchorTail q
      have hleftField : (inputs q).fieldLeft < anchor (q + N) := by
        linarith
      exact hcommonLeft.trans_lt hleftField
    have hroot : ((anchor (q + N) : ℝ) : ℂ) ∈
        ((P.member (q + N)).test.geometry.room true C.firstBand).domain := by
      have hstart : (P.member (q + N)).test.geometry.commonStart < anchor (q + N) := hcommon
      have hbandStart : ((P.member (q + N)).test.geometry.room true C.firstBand).start <
          anchor (q + N) := by
        rw [(P.member (q + N)).test.geometry.common_start]
        exact hstart
      exact (P.member (q + N)).test.geometry.root_ray C.firstBand C.firstBand_zero true
        (anchor (q + N)) hbandStart
    simp only [coupledInterior, Set.mem_ofPred_eq]
    refine ⟨hroot, ?_, ?_⟩
    · intro hpositive
      have hzero : C.firstBand.val = 0 := C.firstBand_zero
      omega
    · intro hlt
      have hstart : (P.member (q + N)).test.geometry.commonStart < anchor (q + N) := hcommon
      have hroomStart : ((P.member (q + N)).test.geometry.room true C.firstBand).start <
          anchor (q + N) := by
        rw [(P.member (q + N)).test.geometry.common_start]
        exact hstart
      have hcontour := ((P.member (q + N)).test.geometry.room true C.firstBand).collar_small
        (anchor (q + N)) hroomStart
      have hroom := ((P.member (q + N)).test.geometry.room true C.firstBand).ordered
        (anchor (q + N)) hroomStart
      have hwidth := ((P.member (q + N)).test.geometry.room true C.firstBand).collar_positive
        (anchor (q + N)) hroomStart
      have hpositive : 0 <
          ((P.member (q + N)).test.geometry.room true C.firstBand).good (anchor (q + N)) -
            ((P.member (q + N)).test.geometry.room true C.firstBand).collarWidth
              (anchor (q + N)) := by
        linarith [hcontour.1, hcontour.2]
      simpa [signedHeight, lateralSign] using hpositive
  · intro q sign z hz
    rw [(hsource q).2.1, (inputs q).windowDomain sign] at hz
    exact (inputs q).inWindow_of_leftEdge
      ((inputs q).leftEdge_le_fieldLeft.trans (le_of_lt hz.2))

#print axioms TerminalSourcesAtMargin.mono
#print axioms exists_uniform_terminal_source_at

end Hilbert16.CleanRoom
