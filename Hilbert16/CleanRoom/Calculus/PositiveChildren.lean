import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveCleanedCut
import Hilbert16.CleanRoom.Calculus.PositiveGaps
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.ExpLinear
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.NumericalWeightThreshold
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.PacketCalculus.Pending.OrdinaryCoefficientJetBound
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.Retest.FormalArray
/-! # Weighted children of a transition on the owning fringe

A child of a transition at band `j` is a raw of the next band, demanded on the owning `j`-fringe. On that fringe the
next band lies below its side, so the label growth of the child applies there with the scale of the next band; a side
weight large against the growth constant turns this into an arbitrarily small fraction of the scale of band `j`. The
weight of exponent `a` decays at rate `a` up to a further small loss. A weighted child of exponent `a` is therefore
bounded by `exp (-(a - 2η) Re Z_j)` there. Source: `03-separation.tex:142–172`; `04-calculus.tex:291–309,561–575`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The polynomial factor of a weighted child jet: the weight factors over the splits of the word. -/
def childWeightFactor (F : FlagSignature m k) (j : Fin m) (word : List (ComplexDerivativeSlot (n + k)))
    (a B : ℝ) : ℝ :=
  ((wordSplits word).map fun qp =>
    Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F j qp.1 a B (((m : ℝ) + 1) * Real.exp 1)).sum

theorem childWeightFactor_nonneg (F : FlagSignature m k) (j : Fin m) (word : List (ComplexDerivativeSlot (n + k)))
    (a B : ℝ) : 0 ≤ childWeightFactor F j word a B := by
  unfold childWeightFactor
  apply List.sum_nonneg
  intro x hx
  obtain ⟨qp, _, rfl⟩ := List.mem_map.mp hx
  exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg _ _ _ _ _ _

private theorem norm_list_sum_le {α : Type} (l : List α) (f : α → ℂ) :
    ‖(l.map f).sum‖ ≤ (l.map fun x => ‖f x‖).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem list_sum_le {α : Type} (l : List α) (f g : α → ℝ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem list_sum_mul {α : Type} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

variable {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- On the owning fringe, a growth bound at the next band with constant `K` becomes a bound by `η Re Z_j + max K 0`:
for `K ≥ 0` by a side weight at least `2 (K + 1) / η`, and for `K < 0` because the next scale and the entering cost
are nonnegative. Source: `03-separation.tex:142–172`; `04-calculus.tex:291–309`. -/
theorem next_phase_growth_max {E : ∀ i, PacketEvaluation C (A.test i)} (B : UniformPacketBounds A E) (K : ℝ)
    {η : ℝ} (hη : 0 < η) (side : 2 * (K + 1) / η ≤ R.minimumSideWeight) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ (i : ι) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign j).fringe →
        B.threshold.Ready (A.test i).path z.re → H.Ready (A.test i).path z.re →
        ∀ v : ℂ,
          logPlusNorm v ≤
            K * (((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).scale ⟨j.val + 1, hj⟩ z).re +
            K * (A.test i).path.enteringExceptional ⟨j.val + 1, hj⟩ →
          logPlusNorm v ≤ η * (((A.test i).geometry.determination sign j).scale j z).re + max K 0 := by
  by_cases hK : 0 ≤ K
  · obtain ⟨H, common, next⟩ := Hilbert16.PacketCalculus.SourceAlgebra.next_phase_growth_at_margin_numerical
      B K hK η hη side
    refine ⟨H, common, fun i sign j hj z fringe ready ready' v hv => ?_⟩
    rw [max_eq_left hK]
    exact next i sign j hj z fringe ready ready' v hv
  · push_neg at hK
    refine ⟨⟨[]⟩, fun e he => by simp at he, fun i sign j hj z fringe _ _ v hv => ?_⟩
    have nextRoom := ((Hilbert16.PacketCalculus.SourceAlgebra.fringe_subset_next_belowSide
      (A.test i).geometry hj fringe).1).1
    have nextScale := packetTestScale_nonneg (A.test i) sign ⟨j.val + 1, hj⟩ z nextRoom
    have ownScale := packetTestScale_nonneg (A.test i) sign j z fringe.1
    have entering := (A.test i).path.enteringExceptional_nonnegative ⟨j.val + 1, hj⟩
    rw [max_eq_right hK.le]
    nlinarith

/-- On a reply on the family itself, a weighted child of a transition below the last band is bounded on the owning
fringe by `exp (-(a - 2η) Re Z_j)` at the forward targets of a common far threshold, once its fringe use is a demand of
a request with label growth `K` ready there and the side weight is at least `2 (K + 1) / η`.
Source: `03-separation.tex:142–172`; `04-calculus.tex:291–309,561–575`. -/
theorem weightedChild_bound (O : FlagPacketResponse A seed)
    (forward : ∃ H : RateThreshold m, CommonFar A H ∧ ResponseAtTargets O H)
    {L : PacketRequest m n k b} {K : ℝ} {HL : RateThreshold m}
    (growth : PacketLabelGrowthAt O.family O.evaluation L HL K)
    (growthReady : ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i z, ForwardTarget A H i z → HL.Ready (A.test i).path z.re)
    {asked : PacketRequest m n k b} (wordsR : ∀ word ∈ asked.derivatives, word ∈ R.derivatives)
    (words : ∀ word ∈ asked.derivatives, word ∈ L.derivatives)
    {η : ℝ} (hη : 0 < η) (side : 2 * (K + 1) / η ≤ R.minimumSideWeight) :
    ∃ (B : ℝ) (H : RateThreshold m), 1 ≤ B ∧ CommonFar A H ∧
      ∀ i (t : TransitionRequest m) (a : ℝ) (h : t.band.val + 1 < m),
        (⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩ : PacketDomainUse m) ∈
          L.domainUses →
        ∀ word ∈ asked.derivatives, ∀ z, z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe →
          ForwardTarget A H i z →
          ‖transitionChildJet (O.evaluation i) t a word z‖ ≤
            childWeightFactor F t.band word a B * Real.exp (max K 0) *
              Real.exp (-(a - 2 * η) * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨G, cG, readyG⟩ := forward
  obtain ⟨H₀, c₀, ready, window⟩ := exists_response_window O cG readyG
  obtain ⟨Hg, cg, gready⟩ := growthReady
  obtain ⟨Hn, cn, next⟩ := next_phase_growth_max O.bounds.toUniformPacketBounds K hη side
  obtain ⟨B, hB, weight⟩ := Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJet_family_small_loss O.bounds η hη
  let Hw := Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold O.family η
  have cw : CommonFar A Hw := Hilbert16.ExponentialMonomial.transitionWeightLossThreshold_commonFar O.family η
  have cn' : CommonFar A Hn := cn
  let far : RateThreshold m := ⟨H₀.comparisons ++ (Hg.comparisons ++ (Hn.comparisons ++ Hw.comparisons))⟩
  refine ⟨B, far, hB, c₀.append (cg.append (cn'.append cw)), ?_⟩
  intro i t a h use word hword z fringe target
  have t₀ : ForwardTarget A H₀ i z := target.left
  have tg : ForwardTarget A Hg i z := target.right.left
  have tn : ForwardTarget A Hn i z := target.right.right.left
  have tw : ForwardTarget A Hw i z := target.right.right.right
  have bready : O.bounds.threshold.Ready (O.family.test i).path z.re := (ready i z t₀).2
  have nready : Hn.Ready (O.family.test i).path z.re := (O.ready_iff i Hn z.re).mpr tn.2.2
  have wready : Hw.Ready (O.family.test i).path z.re := (O.ready_iff i Hw z.re).mpr tw.2.2
  have lready : HL.Ready (O.family.test i).path z.re := (O.ready_iff i HL z.re).mpr (gready i z tg)
  have room : z ∈ ((O.family.test i).geometry.room t.sign t.band).domain := fringe.1
  have below : z ∈ ((O.family.test i).geometry.room t.sign t.band).belowSide :=
    ((O.family.test i).geometry.room t.sign t.band).fringe_subset_belowSide fringe
  have nextBelow :=
    (Hilbert16.PacketCalculus.SourceAlgebra.fringe_subset_next_belowSide (O.family.test i).geometry h fringe).1
  set S := (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re with hS
  let D : ℝ := ((m : ℝ) + 1) * Real.exp 1
  rw [← explicitChildJet_eq (O.evaluation i) t a word room]
  unfold explicitChildJet
  have term : ∀ qp ∈ wordSplits word,
      ‖Hilbert16.ExponentialMonomial.transitionWeightJet (O.evaluation i) t.sign t.band a qp.1 z *
        ((O.evaluation i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z‖ ≤
      Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a B D *
        (Real.exp (max K 0) * Real.exp (-(a - 2 * η) * S)) := by
    intro qp hqp
    have hsub := Hilbert16.PacketCalculus.wordSplits_sublist word qp hqp
    have w₁ : qp.1 ∈ asked.derivatives := asked.derivatives_sublist word hword qp.1 hsub.1
    have w₂ : qp.2 ∈ asked.derivatives := asked.derivatives_sublist word hword qp.2 hsub.2
    have hw := weight i t.sign t.band a qp.1 (wordsR _ w₁) z below bready wready
    have admitted : z ∈ (O.family.test i).admittedRegion HL t.sign ⟨t.band.val + 1, h⟩ .band :=
      ⟨nextBelow, window i z t₀, lready⟩
    have demand : (O.family.test i).MainDemandAt L t.sign
        ⟨(⟨t.band.val + 1, h⟩ : Fin m).castSucc, Fin.snoc t.prefixValues a⟩ z :=
      .inr ⟨_, use, rfl, rfl, rfl, .inr (.inl ⟨rfl, rfl⟩), fringe⟩
    have hg := growth.raw_growth i t.sign ⟨t.band.val + 1, h⟩ (Fin.snoc t.prefixValues a) qp.2 (words _ w₂) z
      ⟨admitted, demand⟩
    have hn := next i t.sign t.band h z fringe bready nready _ hg
    have hc := Hilbert16.ExponentialMonomial.norm_le_exp_of_logPlusNorm hn
    rw [norm_mul]
    calc _ ≤ (Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a B D *
            Real.exp (-(a - η) * S)) * Real.exp (η * S + max K 0) :=
          mul_le_mul hw hc (norm_nonneg _)
            (mul_nonneg (Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg _ _ _ _ _ _)
              (Real.exp_nonneg _))
      _ = _ := by
          rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
  calc _ ≤ ((wordSplits word).map fun qp =>
          ‖Hilbert16.ExponentialMonomial.transitionWeightJet (O.evaluation i) t.sign t.band a qp.1 z *
            ((O.evaluation i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z‖).sum :=
        norm_list_sum_le _ _
    _ ≤ ((wordSplits word).map fun qp =>
          Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a B D *
            (Real.exp (max K 0) * Real.exp (-(a - 2 * η) * S))).sum :=
        list_sum_le _ _ _ term
    _ = childWeightFactor F t.band word a B * Real.exp (max K 0) * Real.exp (-(a - 2 * η) * S) := by
        rw [list_sum_mul, mul_assoc]
        rfl

#print axioms next_phase_growth_max
#print axioms weightedChild_bound

/-- A terminal label is the leaf of its terminal exponent. -/
theorem label_eq_leaf (α : PacketLabel m) (h : α.1 = Fin.last m) :
    α = PacketLabel.leaf m (α.terminalExponent h) :=
  match α, h with
  | ⟨_, _⟩, rfl => rfl

/-- On a room point, the jet of a terminal raw is the jet of its ordinary coefficient, extended to the free inputs.
Source: `04-calculus.tex:95–109`. -/
theorem terminalRaw_jet_eq {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (α : PacketLabel m)
    (h : α.1 = Fin.last m) (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} {j : Fin m}
    (room : z ∈ (T.geometry.room sign j).domain) (hz : z ∈ E.domain sign α)
    (fits : R.ordinary.larger ⊆ (C.coefficient sign (α.terminalExponent h)).domain) :
    (E.raw sign α).jet word z = complexIndependentJet word
      (fun y => (C.coefficient sign (α.terminalExponent h)).value
        (Hilbert16.ExponentialMonomial.ordinaryProjection y)) (T.input z) :=
  match α, h, hz, fits with
  | ⟨_, v⟩, rfl, hz, fits => by
      obtain ⟨r, jets⟩ := (E.raw sign ⟨Fin.last m, v⟩).sample_representative hz
      refine (jets word).trans ?_
      let projection : ComplexSpace (n + k) → ComplexSpace n := fun x i => x (Fin.castAdd k i)
      have openProjection : IsOpen (projection ⁻¹' R.ordinary.larger) :=
        R.ordinary.larger_open.preimage (continuous_pi fun i => continuous_apply (Fin.castAdd k i))
      have hit : T.input z ∈ projection ⁻¹' R.ordinary.larger := by
        simpa only [projection, mem_preimage, PacketTest.input, Fin.append_left] using
          (T.room_ordinary_range room).2
      refine (Hilbert16.Blueprint.complexIndependentJet_eventuallyEq ?_ word).eq_of_nhds
      filter_upwards [((C.raw sign _).domain_open _).mem_nhds r.contains, openProjection.mem_nhds hit] with x hx hp
      exact C.terminal_identity sign v r.representative x hx (fits hp)

/-- On a reply on the family itself, a weighted terminal child of a transition is bounded on the owning fringe by
`exp (-(a - η) Re Z_j)` at the forward targets of a common far threshold, once the closed larger box lies in the
domain of its ordinary coefficient. Source: `04-calculus.tex:95–109,291–309,494–537`. -/
theorem terminalWeightedChild_bound (O : FlagPacketResponse A seed)
    (forward : ∃ H : RateThreshold m, CommonFar A H ∧ ResponseAtTargets O H) {η : ℝ} (hη : 0 < η)
    {asked : PacketRequest m n k b} (wordsR : ∀ word ∈ asked.derivatives, word ∈ R.derivatives) :
    ∃ (B : ℝ) (H : RateThreshold m), 1 ≤ B ∧ CommonFar A H ∧
      ∀ (t : TransitionRequest m) (a : ℝ) (h : (PacketLabel.child t.band t.prefixValues a).1 = Fin.last m),
        closure R.ordinary.larger ⊆
          (C.coefficient t.sign ((PacketLabel.child t.band t.prefixValues a).terminalExponent h)).domain →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ∀ word ∈ asked.derivatives, ∀ z,
          z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe → ForwardTarget A H i z →
          z ∈ (O.evaluation i).domain t.sign (PacketLabel.child t.band t.prefixValues a) →
          ‖transitionChildJet (O.evaluation i) t a word z‖ ≤
            M * Real.exp (-(a - η) * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  obtain ⟨H₀, c₀, ready⟩ := forward
  obtain ⟨B, hB, weight⟩ := Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJet_family_small_loss O.bounds η hη
  let Hw := Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold O.family η
  have cw : CommonFar A Hw := Hilbert16.ExponentialMonomial.transitionWeightLossThreshold_commonFar O.family η
  refine ⟨B, ⟨H₀.comparisons ++ Hw.comparisons⟩, hB, c₀.append cw, ?_⟩
  intro t a h fits
  let coefficient := C.coefficient t.sign ((PacketLabel.child t.band t.prefixValues a).terminalExponent h)
  choose Mw hMw using fun w : List (ComplexDerivativeSlot (n + k)) =>
    Hilbert16.PacketCalculus.ordinaryCoefficient_jet_bounded coefficient R.ordinary.larger_compact_closure fits w
  let Mc : ℝ := ∑ w ∈ asked.derivatives, |Mw w|
  let Fw : ℝ := ∑ w ∈ asked.derivatives, childWeightFactor F t.band w a B
  have Mc_nonneg : 0 ≤ Mc := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have Fw_nonneg : 0 ≤ Fw := Finset.sum_nonneg fun _ _ => childWeightFactor_nonneg _ _ _ _ _
  refine ⟨Fw * Mc, mul_nonneg Fw_nonneg Mc_nonneg, ?_⟩
  intro i word hword z fringe target hz
  have bready : O.bounds.threshold.Ready (O.family.test i).path z.re := (ready i z target.left).2
  have wready : Hw.Ready (O.family.test i).path z.re := (O.ready_iff i Hw z.re).mpr target.right.2.2
  have room : z ∈ ((O.family.test i).geometry.room t.sign t.band).domain := fringe.1
  have below : z ∈ ((O.family.test i).geometry.room t.sign t.band).belowSide :=
    ((O.family.test i).geometry.room t.sign t.band).fringe_subset_belowSide fringe
  have inside : Hilbert16.ExponentialMonomial.ordinaryProjection ((O.family.test i).input z) ∈
      closure R.ordinary.larger := by
    refine subset_closure ?_
    have range := ((O.family.test i).room_ordinary_range room).2
    convert range using 1
    funext j
    simp only [Hilbert16.ExponentialMonomial.ordinaryProjection_apply, PacketTest.input, Fin.append_left]
  set S := (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re with hS
  let D : ℝ := ((m : ℝ) + 1) * Real.exp 1
  rw [← explicitChildJet_eq (O.evaluation i) t a word room]
  unfold explicitChildJet
  have term : ∀ qp ∈ wordSplits word,
      ‖Hilbert16.ExponentialMonomial.transitionWeightJet (O.evaluation i) t.sign t.band a qp.1 z *
        ((O.evaluation i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z‖ ≤
      Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a B D *
        (Mc * Real.exp (-(a - η) * S)) := by
    intro qp hqp
    have hsub := Hilbert16.PacketCalculus.wordSplits_sublist word qp hqp
    have w₁ : qp.1 ∈ asked.derivatives := asked.derivatives_sublist word hword qp.1 hsub.1
    have w₂ : qp.2 ∈ asked.derivatives := asked.derivatives_sublist word hword qp.2 hsub.2
    have hw := weight i t.sign t.band a qp.1 (wordsR _ w₁) z below bready wready
    have jet := terminalRaw_jet_eq (O.evaluation i) t.sign (PacketLabel.child t.band t.prefixValues a) h qp.2 room hz
      (subset_closure.trans fits)
    have hc : ‖((O.evaluation i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z‖ ≤ Mc := by
      rw [jet]
      exact (hMw qp.2 _ inside).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun w => |Mw w|) (fun _ _ => abs_nonneg _) w₂))
    rw [norm_mul]
    calc _ ≤ (Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a B D *
            Real.exp (-(a - η) * S)) * Mc :=
          mul_le_mul hw hc (norm_nonneg _)
            (mul_nonneg (Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg _ _ _ _ _ _)
              (Real.exp_nonneg _))
      _ = _ := by ring
  have factor : childWeightFactor F t.band word a B ≤ Fw :=
    Finset.single_le_sum (f := fun w => childWeightFactor F t.band w a B)
      (fun _ _ => childWeightFactor_nonneg _ _ _ _ _) hword
  calc _ ≤ ((wordSplits word).map fun qp =>
          ‖Hilbert16.ExponentialMonomial.transitionWeightJet (O.evaluation i) t.sign t.band a qp.1 z *
            ((O.evaluation i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z‖).sum :=
        norm_list_sum_le _ _
    _ ≤ ((wordSplits word).map fun qp =>
          Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a B D *
            (Mc * Real.exp (-(a - η) * S))).sum :=
        list_sum_le _ _ _ term
    _ = childWeightFactor F t.band word a B * (Mc * Real.exp (-(a - η) * S)) := by
        rw [list_sum_mul]
        rfl
    _ ≤ Fw * (Mc * Real.exp (-(a - η) * S)) :=
        mul_le_mul_of_nonneg_right factor (mul_nonneg Mc_nonneg (Real.exp_nonneg _))
    _ = Fw * Mc * Real.exp (-(a - η) * S) := by ring

#print axioms terminalWeightedChild_bound

end Hilbert16.CleanRoom
