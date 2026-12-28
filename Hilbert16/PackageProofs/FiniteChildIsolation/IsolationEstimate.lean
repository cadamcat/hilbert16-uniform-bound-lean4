import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.ActualRequest
import Hilbert16.PackageProofs.FiniteChildIsolation.CollarChoice
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.CollarInward
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierTerms3
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.FormulaEvaluation
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.LaterTerms1
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.LaterTerms2
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget1
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget3
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget4
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.TransitionAlgebra
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.VerticalPhase
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceEvaluation
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
/-!
# Isolation on the actual finite-child collar

Earlier child upgrades absorb the finite growing multipliers. Positive
later gaps and the transition budget control the other terms on the same
collar, with one positive precision for this finite request.
Source: 03-separation.tex:1065–1102.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology
open IsolationEstimate
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- Estimate the actual isolation formula on the selected collar, where the prefix and the
child raw packets are evaluated, using the finite earlier upgrades and the supplied later
transition. The later retained children of the transition are below the ceiling of its budget,
so they are labels of the collar choice.
Source: 03-separation.tex:46–54,91–112,132–147,1065–1104. -/
theorem exists_child_isolation_estimate {p : Fin m} {ell : Space m} (hp : p.val + 1 < m)
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (earlier : EarlierChildrenUpgraded G a)
    (h : V.History) (hpath : SamePacketPath G.test ((V.state h).family.test ()))
    (hlifts : ((V.state h).evaluation ()).lift = (G.evaluation ()).lift)
    (hchoice : ChildCollarChoice G a earlier h)
    (hzeroth : [] ∈ (V.state h).request.derivatives) :
    ∃ (evaluation : ∀ sign, FormulaEvaluation ((V.state h).evaluation ())
        (childIsolationFormula C sign p ell a)
        ((((V.state h).family.test ()).geometry.room sign p).collar ∩
          ((V.state h).evaluation ()).domain sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∩
          ((V.state h).evaluation ()).domain sign
            (PacketLabel.child p (prefixCoefficients ell p) a)))
      (constant precision : ℝ), 0 < constant ∧ 0 < precision ∧
      ∀ᶠ u in atTop, ∀ sign z,
        z ∈ (((V.state h).family.test ()).geometry.room sign p).collar ∩
          ((V.state h).evaluation ()).domain sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∩
          ((V.state h).evaluation ()).domain sign
            (PacketLabel.child p (prefixCoefficients ell p) a) → z.re = u →
          ‖(evaluation sign).jet [] z‖ ≤
            constant * Real.exp (-precision * ((V.state h).family.test ()).path.joinCost p u) := by
  obtain ⟨KLater, cLater, hKLater, hcLater, hLater⟩ :=
    later_child_terms_decay hp a h hzeroth
  obtain ⟨KEarlier, cEarlier, hKEarlier, hcEarlier, hEarlier⟩ :=
    earlier_child_terms_decay hp G a earlier h hpath hlifts hchoice
  let Sstate := V.state h
  let T := Sstate.family.test ()
  let Ev := Sstate.evaluation ()
  let Bnd := Sstate.bounds
  let Ggeom := T.geometry
  let P := T.path
  let α := prefixCoefficients ell p
  let budget : Bool → ℝ := fun sign => Classical.choose (hchoice.transition sign)
  have hspec : ∀ sign, a < budget sign ∧
      (⟨sign, p, prefixCoefficients ell p, budget sign⟩ : TransitionRequest m) ∈
        (V.state h).request.transitions ∧
      ∀ c ∈ C.tree.children sign p (prefixCoefficients ell p), a < c →
        c < max 0 (budget sign) + 1 →
        (sign, PacketLabel.child p (prefixCoefficients ell p) c) ∈
          (V.state h).request.labels :=
    fun sign => Classical.choose_spec (hchoice.transition sign)
  let Tr : ∀ sign, UniformTransition Sstate.family Sstate.evaluation
      (⟨sign, p, prefixCoefficients ell p, budget sign⟩ : TransitionRequest m)
      Bnd.threshold Bnd.constant :=
    fun sign => Bnd.transition
      (⟨sign, p, prefixCoefficients ell p, budget sign⟩ : TransitionRequest m)
      (hspec sign).2.1
  let cTail : Bool → ℝ := fun sign =>
    (budget sign - a) * (Real.exp (-((1 : ℝ) / 100)) * Ggeom.epsilon p / 2)
  let cChild : ℝ := min cLater cEarlier
  let precision : ℝ := min (min (cTail true) (cTail false)) cChild
  let Kchild : ℝ := max KLater KEarlier
  let N : Bool → ℕ := fun sign => (Tr sign).truncation.terms.card
  let maxN : ℝ := max (N true : ℝ) (N false : ℝ)
  let constant : ℝ := Bnd.constant + maxN * Kchild
  have hcTail : ∀ sign, 0 < cTail sign := by
    intro sign
    exact mul_pos (sub_pos.mpr (hspec sign).1)
      (div_pos (mul_pos (Real.exp_pos _) (Ggeom.epsilon_positive p)) (by norm_num))
  have hprecPos : 0 < precision :=
    lt_min (lt_min (hcTail true) (hcTail false)) (lt_min hcLater hcEarlier)
  have hKchild0 : 0 ≤ Kchild := le_trans hKLater.le (le_max_left _ _)
  have hconstPos : 0 < constant := by
    have hnn : 0 ≤ maxN * Kchild :=
      mul_nonneg (le_trans (Nat.cast_nonneg _) (le_max_left _ _)) hKchild0
    exact add_pos_of_pos_of_nonneg Bnd.constant_positive hnn
  let isoEval : ∀ sign, FormulaEvaluation Ev (childIsolationFormula C sign p ell a)
      ((Ggeom.room sign p).collar ∩ Ev.domain sign ⟨p.castSucc, α⟩ ∩
        Ev.domain sign (PacketLabel.child p α a)) :=
    fun sign => childIsolationFormulaEvaluation Ev sign p ell a
      (fun z hz => hz.1.1.1) (fun z hz => hz.1.2) (fun z hz => hz.2)
  refine ⟨isoEval, constant, precision, hconstPos, hprecPos, ?_⟩
  have herr : ∀ᶠ u in atTop, Ggeom.error.value u ≤ (1 : ℝ) / 100 := by
    have hlt : ∀ᶠ u in atTop, Ggeom.error.value u < (1 : ℝ) / 100 :=
      (tendsto_order.mp Ggeom.error.tends_zero).2 _ (by norm_num : (0 : ℝ) < 1 / 100)
    exact hlt.mono fun _ hu => hu.le
  have hReady : ∀ᶠ u in atTop, Bnd.threshold.Ready P u := by
    apply eventually_forall_list
    intro e he
    exact ((Bnd.comparisons_diverge () e he).eventually (eventually_ge_atTop e.2))
  have hAnchor : ∀ᶠ u in atTop, T.workingAnchor - Sstate.request.backstep ≤ u :=
    eventually_ge_atTop _
  have hLaterPin : ∀ᶠ u in atTop, ∀ sign (b : ℝ), a < b →
      ((sign, PacketLabel.child p (prefixCoefficients ell p) b) ∈ (V.state h).request.labels ∨
        ({sign := sign, label := PacketLabel.child p (prefixCoefficients ell p) b,
          backgroundNode := none, owner := p, region := .fringe} : PacketDomainUse m) ∈
            (V.state h).request.domainUses) →
      ∀ z ∈ (((V.state h).family.test ()).geometry.room sign p).collar, z.re = u →
        ‖Complex.exp (((a - b : ℝ) : ℂ) *
            (((V.state h).family.test ()).geometry.determination sign p).scale p z) *
          (((V.state h).evaluation ()).raw sign
            (PacketLabel.child p (prefixCoefficients ell p) b)).jet [] z‖ ≤
        KLater * Real.exp (-cLater * ((V.state h).family.test ()).path.joinCost p u) :=
    hLater
  refine ((((hLaterPin.and hEarlier).and (herr.and hReady)).and hAnchor).mono) ?_
  intro u hpack sign z hzD hre
  have huLater := hpack.1.1.1
  have huEarlier := hpack.1.1.2
  have huErr := hpack.1.2.1
  have huReady := hpack.1.2.2
  have hz : z ∈ (Ggeom.room sign p).collar := hzD.1.1
  have hstart : (Ggeom.room sign p).start < z.re := hz.1.1
  have hrate : 0 < P.rate p z.re := Ggeom.rates_positive sign p z.re hstart
  have hwidth := Ggeom.collar_width_quarter sign p z.re hstart
  have herror : Ggeom.error.value z.re ≤ 1 / 100 := by
    rw [hre]
    exact huErr
  have hthin := quarter_collar_is_thin (P.rate p z.re) (Ggeom.epsilon p)
    ((Ggeom.room sign p).collarWidth z.re) (Ggeom.error.value z.re) hrate
    (Ggeom.epsilon_positive p).le (Ggeom.error.nonnegative z.re) herror hwidth
  have hreadyZ : Bnd.threshold.Ready P z.re := by
    rw [hre]
    exact huReady
  have hwinZ : T.InWindow Bnd.threshold z.re :=
    ⟨by rw [hre]; exact hpack.2, hreadyZ⟩
  let J : ℝ := P.joinCost p z.re
  have hJdef : J = P.joinCost p z.re := rfl
  have hJ0 : 0 ≤ J := by
    rw [hJdef, FreePath.joinCost, FreePath.scale]
    exact div_nonneg (Real.exp_pos _).le hrate.le
  have hJeq : J = P.joinCost p u := by
    rw [hJdef, hre]
  have hprecTail : precision ≤ cTail sign := by
    cases sign with
    | true =>
        exact (min_le_left (min (cTail true) (cTail false)) cChild).trans
          (min_le_left (cTail true) (cTail false))
    | false =>
        exact (min_le_left (min (cTail true) (cTail false)) cChild).trans
          (min_le_right (cTail true) (cTail false))
  have hprecLater : precision ≤ cLater :=
    (min_le_right (min (cTail true) (cTail false)) cChild).trans (min_le_left cLater cEarlier)
  have hprecEarlier : precision ≤ cEarlier :=
    (min_le_right (min (cTail true) (cTail false)) cChild).trans (min_le_right cLater cEarlier)
  let margin : ℝ := Real.exp (-Ggeom.error.value z.re) * Ggeom.epsilon p / 2
  have htailRelax : Bnd.constant * Real.exp (-(budget sign - a) * margin * J) ≤
      Bnd.constant * Real.exp (-precision * J) := by
    have hExp : Real.exp (-((1 : ℝ) / 100)) ≤ Real.exp (-Ggeom.error.value z.re) :=
      Real.exp_le_exp.mpr (neg_le_neg herror)
    have hmargin : Real.exp (-((1 : ℝ) / 100)) * Ggeom.epsilon p / 2 ≤ margin := by
      have hmul := mul_le_mul_of_nonneg_right hExp (Ggeom.epsilon_positive p).le
      simpa [margin] using div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 2)
    have hscaled : cTail sign ≤ (budget sign - a) * margin := by
      have hmul := mul_le_mul_of_nonneg_left hmargin (sub_pos.mpr (hspec sign).1).le
      simpa [cTail, margin] using hmul
    have hprod : precision * J ≤ ((budget sign - a) * margin) * J :=
      mul_le_mul_of_nonneg_right (hprecTail.trans hscaled) hJ0
    have harg : -(budget sign - a) * margin * J ≤ -precision * J := by
      have hL : -(budget sign - a) * margin * J = -((budget sign - a) * margin * J) := by ring
      have hR : -precision * J = -(precision * J) := by ring
      rw [hL, hR]
      exact neg_le_neg hprod
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) Bnd.constant_positive.le
  let rem := (Tr sign).truncation.terms.toList.filter (· ≠ a)
  have hEach : ∀ t ∈ rem,
      ‖Complex.exp (((a - t : ℝ) : ℂ) * (Ggeom.determination sign p).scale p z) *
        (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖ ≤
        Kchild * Real.exp (-precision * J) := by
    intro t ht
    have htne : t ≠ a := of_decide_eq_true (List.mem_filter.mp ht).2
    have htList : t ∈ (Tr sign).truncation.terms.toList := (List.mem_filter.mp ht).1
    have htFin : t ∈ (Tr sign).truncation.terms := Finset.mem_toList.mp htList
    obtain ⟨hchild, _hcut⟩ := ((Tr sign).truncation.exact_terms t).mp htFin
    rcases lt_trichotomy t a with hlt | heq | hgt
    · have hset : t ∈ earlierChildSet C p ell a := by
        refine ⟨?_, hlt⟩
        cases sign with
        | false => exact Or.inr hchild
        | true => exact Or.inl hchild
      have hdom : z ∈ Ev.domain sign (PacketLabel.child p α t) := by
        have hzF : z ∈ T.admittedRegion Bnd.threshold sign p .fringe :=
          ⟨BandRoom.collar_subset_fringe (Ggeom.room sign p) hz, hwinZ⟩
        have hatom := transition_child_mem_atoms (C := C) sign p α
          (Tr sign).truncation.terms.toList htList
        have hmem := ((Tr sign).evaluation ()).atom_domains _ hatom hzF
        simpa [PacketAtom.domain] using hmem
      have hraw := huEarlier sign t hset z hz hre hdom
      have hrawJ : ‖Complex.exp (((a - t : ℝ) : ℂ) *
            (Ggeom.determination sign p).scale p z) *
          (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖ ≤
          KEarlier * Real.exp (-cEarlier * J) := by
        simpa [hJdef, hre] using hraw
      have hdec : Real.exp (-cEarlier * J) ≤ Real.exp (-precision * J) :=
        Real.exp_le_exp.mpr <| by
          have hL : -cEarlier * J = -(cEarlier * J) := by ring
          have hR : -precision * J = -(precision * J) := by ring
          rw [hL, hR]
          exact neg_le_neg (mul_le_mul_of_nonneg_right hprecEarlier hJ0)
      refine hrawJ.trans ?_
      calc
        KEarlier * Real.exp (-cEarlier * J) ≤ Kchild * Real.exp (-cEarlier * J) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
        _ ≤ Kchild * Real.exp (-precision * J) :=
          mul_le_mul_of_nonneg_left hdec hKchild0
    · exact absurd heq htne
    · have hlab := (hspec sign).2.2 t hchild hgt
        (((V.state h).bounds.transition _ (hspec sign).2.1).truncation_terms t htFin)
      have hraw := huLater sign t hgt (Or.inl hlab) z hz hre
      have hrawJ : ‖Complex.exp (((a - t : ℝ) : ℂ) *
            (Ggeom.determination sign p).scale p z) *
          (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖ ≤
          KLater * Real.exp (-cLater * J) := by
        simpa [hJdef, hre] using hraw
      have hdec : Real.exp (-cLater * J) ≤ Real.exp (-precision * J) :=
        Real.exp_le_exp.mpr <| by
          have hL : -cLater * J = -(cLater * J) := by ring
          have hR : -precision * J = -(precision * J) := by ring
          rw [hL, hR]
          exact neg_le_neg (mul_le_mul_of_nonneg_right hprecLater hJ0)
      refine hrawJ.trans ?_
      calc
        KLater * Real.exp (-cLater * J) ≤ Kchild * Real.exp (-cLater * J) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ Kchild * Real.exp (-precision * J) :=
          mul_le_mul_of_nonneg_left hdec hKchild0
  have hsumLe := list_mapped_sum_le rem
    (fun t => ‖Complex.exp (((a - t : ℝ) : ℂ) * (Ggeom.determination sign p).scale p z) *
      (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖) hEach
  have hlenR : (rem.length : ℝ) ≤ maxN := by
    have hlenNat : rem.length ≤ N sign := by
      simpa [rem, N, Finset.length_toList] using
        List.length_filter_le (· ≠ a) (Tr sign).truncation.terms.toList
    have hcast : (rem.length : ℝ) ≤ (N sign : ℝ) := by exact_mod_cast hlenNat
    cases sign with
    | true => exact hcast.trans (le_max_left _ _)
    | false => exact hcast.trans (le_max_right _ _)
  have hsum2 : (rem.map fun t =>
      ‖Complex.exp (((a - t : ℝ) : ℂ) * (Ggeom.determination sign p).scale p z) *
        (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖).sum ≤
      maxN * Kchild * Real.exp (-precision * J) := by
    calc
      _ ≤ (rem.length : ℝ) * (Kchild * Real.exp (-precision * J)) := hsumLe
      _ ≤ maxN * (Kchild * Real.exp (-precision * J)) :=
          mul_le_mul_of_nonneg_right hlenR
            (mul_nonneg hKchild0 (Real.exp_pos _).le)
      _ = maxN * Kchild * Real.exp (-precision * J) := by ring
  have hsplit : ‖(isoEval sign).jet [] z‖ ≤
      Bnd.constant * Real.exp (-(budget sign - a) * margin * J) +
        (rem.map fun t =>
          ‖Complex.exp (((a - t : ℝ) : ℂ) * (Ggeom.determination sign p).scale p z) *
            (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖).sum := by
    by_cases haMem : a ∈ (Tr sign).truncation.terms
    · simpa [margin, hJdef, rem] using
        childIsolation_of_uniform_transition sign p ell a (budget sign) Bnd.constant
          (Tr sign) () (isoEval sign) hz hzD hthin haMem hzeroth hwinZ
          (le_of_lt (hspec sign).1) Bnd.constant_positive.le
    · have hcutoff : a < (Tr sign).truncation.cutoff :=
        lt_trans (hspec sign).1 (Tr sign).truncation.deeper
      have hmiss : a ∉ C.tree.children sign p α := by
        intro hchild
        exact haMem (((Tr sign).truncation.exact_terms a).2 ⟨hchild, hcutoff⟩)
      have hnot : a ∉ (Tr sign).truncation.terms.toList := by
        intro ht
        exact haMem (Finset.mem_toList.mp ht)
      simpa [margin, hJdef, rem, α] using
        isolation_absent_collar_norm h sign a (budget sign) Bnd.constant (Tr sign)
          (isoEval sign) hz hzD hthin hmiss hnot hzeroth hwinZ
          (le_of_lt (hspec sign).1) Bnd.constant_positive.le
  have hfactor : Bnd.constant * Real.exp (-precision * J) +
      maxN * Kchild * Real.exp (-precision * J) =
      constant * Real.exp (-precision * J) := by
    simp only [constant]
    ring
  calc
    ‖(isoEval sign).jet [] z‖ ≤
        Bnd.constant * Real.exp (-(budget sign - a) * margin * J) +
          (rem.map fun t =>
            ‖Complex.exp (((a - t : ℝ) : ℂ) * (Ggeom.determination sign p).scale p z) *
              (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖).sum := hsplit
    _ ≤ Bnd.constant * Real.exp (-precision * J) +
          (rem.map fun t =>
            ‖Complex.exp (((a - t : ℝ) : ℂ) * (Ggeom.determination sign p).scale p z) *
              (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖).sum :=
        add_le_add htailRelax le_rfl
    _ ≤ Bnd.constant * Real.exp (-precision * J) +
          maxN * Kchild * Real.exp (-precision * J) := add_le_add le_rfl hsum2
    _ = constant * Real.exp (-precision * J) := hfactor
    _ = constant * Real.exp (-precision * P.joinCost p u) := by rw [hJeq]

/-- Far along the path every point of the new collar is in the working window of the state, so
the prefix packet (an atom of the transition at the chosen budget, evaluated on its admitted
fringe) and the selected child (a requested label of the next band, evaluated on its admitted
band) are evaluated there. Source: 03-separation.tex:91–112,1065–1104. -/
theorem eventually_isolationCollar_in_domains {p : Fin m} {ell : Space m} (hp : p.val + 1 < m)
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (earlier : EarlierChildrenUpgraded G a)
    (h : V.History) (hchoice : ChildCollarChoice G a earlier h) :
    ∀ᶠ u in atTop, ∀ sign z,
      z ∈ (((V.state h).family.test ()).geometry.room sign p).collar → z.re = u →
        z ∈ ((V.state h).evaluation ()).domain sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∧
        z ∈ ((V.state h).evaluation ()).domain sign
          (PacketLabel.child p (prefixCoefficients ell p) a) := by
  classical
  let S : PacketPathState C := V.state h
  let T : PacketTest F n b S.request := S.family.test ()
  let Ev := S.evaluation ()
  let Bnd := S.bounds
  let α := prefixCoefficients ell p
  let next : Fin m := ⟨p.val + 1, hp⟩
  have hReady : ∀ᶠ u in atTop, Bnd.threshold.Ready T.path u := by
    apply eventually_forall_list
    intro e he
    exact ((Bnd.comparisons_diverge () e he).eventually (eventually_ge_atTop e.2))
  have hAnchor : ∀ᶠ u in atTop, T.workingAnchor - S.request.backstep ≤ u :=
    eventually_ge_atTop _
  refine ((hReady.and Ev.coverage_ready).and hAnchor).mono ?_
  intro u hu sign z hz hre
  subst hre
  obtain ⟨budget, _hab, ht, -⟩ := hchoice.transition sign
  constructor
  · have hatom := transition_prefix_mem_atoms (C := C) sign p α
      (Bnd.transition _ ht).truncation.terms.toList
    have hzF : z ∈ T.admittedRegion Bnd.threshold sign p .fringe :=
      ⟨BandRoom.collar_subset_fringe (T.geometry.room sign p) hz, hu.2, hu.1.1⟩
    have hmem := ((Bnd.transition _ ht).evaluation ()).atom_domains _ hatom hzF
    simpa [PacketAtom.domain] using hmem
  · have hsel := hchoice.selected sign
    rw [child_label_eq_castSucc hp a] at hsel
    have hin' := collar_inward_next T.geometry hp hz
    have hin : z ∈ T.admittedRegion Ev.coverageThreshold sign next .band :=
      ⟨⟨hin'.1, hin'.2.2.le⟩, hu.2, hu.1.2⟩
    have hband := Ev.requested_band sign next (Fin.snoc α a) hsel hin
    have hlabel : PacketLabel.child p α a = ⟨next.castSucc, Fin.snoc α a⟩ := by
      simpa [α, next] using child_label_eq_castSucc hp a
    rw [hlabel]
    exact hband

end Hilbert16.PackageProofs.FiniteChildIsolation
