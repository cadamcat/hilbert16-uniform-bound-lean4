import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundChildGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundChildWeights
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundTransitionJets
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointBackgroundChildren
import Hilbert16.PacketCalculus.OutputEstimates
/-! # The background transitions of a polynomial at the demands of its context

A polynomial has the backgrounds of its context. Its canonical background transitions are estimated from the context
alone. The context may have further finite demands, which the inputs of the polynomial do not have.
Source: `03-separation.tex:91–98,132–147`; `04-calculus.tex:46–77,101–109,141–158,280–313`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

open private labelGrowth_abs from Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointBackgroundChildren

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {ι : Type}

namespace ReadsBackgrounds

variable {K K' K'' : PacketCore Tag F n b} {R R' R'' : PacketRequest m n k b} {T : PacketTest F n b R}
  {T' : PacketTest F n b R'} {T'' : PacketTest F n b R''} {E : PacketEvaluation K T} {E' : PacketEvaluation K' T'}
  {E'' : PacketEvaluation K'' T''}

theorem trans (first : ReadsBackgrounds E E') (second : ReadsBackgrounds E' E'') : ReadsBackgrounds E E'' where
  background sign j l word z := (second.background sign j l word z).trans (first.background sign j l word z)
  logarithm sign j l word z := (second.logarithm sign j l word z).trans (first.logarithm sign j l word z)
  domain l sign α := (second.domain l sign α).trans (first.domain l sign α)
  raw l sign α word z := (second.raw l sign α word z).trans (first.raw l sign α word z)

/-- An equal core keeps the backgrounds. -/
theorem cast (reads : ReadsBackgrounds E E') {D D' : PacketCore Tag F n b} (h : K = D) (h' : K' = D') :
    ReadsBackgrounds (evaluationCastCore h E) (evaluationCastCore h' E') := by
  subst h
  subst h'
  exact reads

/-- The remainder of a background transition reads these jets only. -/
theorem remainder (reads : ReadsBackgrounds E E') (l : Fin m) (sign : Bool) (j : Fin m) (terms : Finset ℝ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    frameBackgroundRemainderJet E' l sign j terms word z = frameBackgroundRemainderJet E l sign j terms word z := by
  have scale (u : List (ComplexDerivativeSlot (n + k))) : expScaleJet E' sign j u z = expScaleJet E sign j u z := by
    simp only [expScaleJet, reads.logarithm]
  have weight (c : ℝ) (u : List (ComplexDerivativeSlot (n + k))) :
      transitionWeightJet E' sign j c u z = transitionWeightJet E sign j c u z := by
    simp only [transitionWeightJet, scale, reads.logarithm]
  simp only [frameBackgroundRemainderJet, weight, reads.background, reads.raw]

end ReadsBackgrounds

/-- The canonical background transitions of a polynomial, estimated from its context at the demands of the context.
Source: `03-separation.tex:91–98,132–147`; `04-calculus.tex:46–77,101–109,141–158,280–313`. -/
theorem polynomialBackgrounds_of_context {A : PacketTuple C s} {p : PacketPolynomial s} {O I Q R Src : PacketRequest m n k b}
    (T : ControlledPacketTests F b O ι) {Ec : ∀ i, PacketEvaluation C ((T.withItems I).test i)}
    (Bc : DifferentiatedPacketBounds (T.withItems I) Ec)
    (hbg : (frameBackgroundSourceRequest C Src).Refines (O.withItems I)) {g : ℝ}
    (growth : PacketLabelGrowth (T.withItems I) Ec (frameBackgroundSourceRequest C Src) g)
    (hside : 4 * (|g| + 1) / frameBackgroundMargin C Src ≤ O.minimumSideWeight)
    (hRS : R.Refines Src) (hRO : R.Refines (O.withItems Q))
    (E : ∀ i, PacketEvaluation (framePolyCore A p)
      (((T.withItems Q).weaken (PacketRequest.frameOverlay_refines_right hRO) rfl).test i))
    (reads : ∀ i, ReadsBackgrounds (Ec i) (E i)) :
    ∃ (H : RateThreshold m) (K : ℝ), 0 ≤ K ∧ (∀ e ∈ H.comparisons, ∃ d ∈ T.threshold.comparisons, e.1 = d.1) ∧
      ∃ U : ∀ (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
        (_ : t ∈ R.transitions) (_ : t.Matches sign j 0),
        UniformBackgroundTransition ((T.withItems Q).weaken (PacketRequest.frameOverlay_refines_right hRO) rfl) E
          l sign j t.budget H K,
        ∀ l sign j t ht matchAt, (U l sign j t ht matchAt).truncation =
          sourcePrefixTruncation ((framePolyCore A p).backgroundAtlas l).tree sign j 0 t.budget := by
  classical
  obtain ⟨H₀, D, hD, names₀, _, children⟩ := frameBackgroundChildren_weighted_bound_with_terminal_tail
    Src (O.withItems I) hbg (T.withItems I) Ec |g| (abs_nonneg _) (labelGrowth_abs growth) Bc hside
  obtain ⟨N, hN, finite⟩ := frameBackgroundChild_finite_bounds (C := C) Src 0 0
  have hSI : Src.Refines (O.withItems I) := (frameBackgroundSourceRequest_refines C Src).trans hbg
  have hRI : R.Refines (O.withItems I) := hRS.trans hSI
  have inSource (t : TransitionRequest m) (ht : t ∈ R.transitions) : t ∈ Src.transitions := hRS.2.2.2.2.2.2.1 t ht
  have inContext (t : TransitionRequest m) (ht : t ∈ R.transitions) : t ∈ (O.withItems I).transitions :=
    hRI.2.2.2.2.2.2.1 t ht
  let H : RateThreshold m := ⟨Bc.threshold.comparisons ++ H₀.comparisons⟩
  have base (i : ι) (x : ℝ) (h : H.Ready (T.test i).path x) : Bc.threshold.Ready (T.test i).path x :=
    fun d hd => h d (List.mem_append_left _ hd)
  have late (i : ι) (x : ℝ) (h : H.Ready (T.test i).path x) : H₀.Ready (T.test i).path x :=
    fun d hd => h d (List.mem_append_right _ hd)
  let old (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m) (ht : t ∈ R.transitions)
      (matchAt : t.Matches sign j 0) := Bc.background_transition l sign j t (inContext t ht) matchAt
  have fringe (i : ι) (sign : Bool) (j : Fin m) {z : ℂ}
      (hz : z ∈ (((T.withItems Q).weaken (PacketRequest.frameOverlay_refines_right hRO) rfl).test i).admittedRegion
        H sign j .fringe) : z ∈ (((T.withItems I).test i).geometry.room sign j).fringe :=
    ((T.withItems Q).test i).weaken_fringe_subset (PacketRequest.frameOverlay_refines_right hRO) hz.1
  have window (i : ι) (sign : Bool) (j : Fin m) {z : ℂ}
      (hz : z ∈ (((T.withItems Q).weaken (PacketRequest.frameOverlay_refines_right hRO) rfl).test i).admittedRegion
        H sign j .fringe) : ((T.withItems I).test i).InWindow H z.re := hz.2
  have childDomain (i : ι) (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m) (ht : t ∈ R.transitions) (matchAt : t.Matches sign j 0)
      (a : ℝ) (ha : a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms) :
      (((T.withItems Q).weaken (PacketRequest.frameOverlay_refines_right hRO) rfl).test i).admittedRegion H sign j .fringe ⊆
        (E i).backgroundRawDomain l sign (PacketLabel.child j 0 a) := by
    intro z hz
    rw [(reads i).domain]
    exact frameBackgroundSourceRequest_child_domain C Src hbg (Ec i) l sign j t (inSource t ht) matchAt a ha
      (fringe i sign j hz) (Bc.coverage i z ⟨(window i sign j hz).1, base i _ (window i sign j hz).2⟩)
  let K := Bc.constant + N * D
  have hK : 0 ≤ K := add_nonneg Bc.constant_positive.le (mul_nonneg (zero_le_one.trans hN) (zero_le_one.trans hD))
  let U (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m) (ht : t ∈ R.transitions)
      (matchAt : t.Matches sign j 0) :
      UniformBackgroundTransition ((T.withItems Q).weaken (PacketRequest.frameOverlay_refines_right hRO) rfl) E
        l sign j t.budget H K :=
    { truncation := sourcePrefixTruncation ((framePolyCore A p).backgroundAtlas l).tree sign j 0 t.budget
      cutoff_positive := sourcePrefixTruncation_positive _ _ _ _ _
      truncation_terms := fun a ha =>
        ((sourcePrefixTruncation ((framePolyCore A p).backgroundAtlas l).tree sign j 0 t.budget).exact_terms a).mp ha |>.2
      evaluation := fun i => frameBackgroundTransitionFormulaEvaluation (E i) l sign j
        (sourcePrefixTruncation ((framePolyCore A p).backgroundAtlas l).tree sign j 0 t.budget).terms
        (fun _ hz => hz.1) (childDomain i l sign j t ht matchAt)
      estimate := by
        intro i word hw z point
        have hz := fringe i sign j point
        have time := window i sign j point
        change word ∈ R.derivatives at hw
        change ‖frameBackgroundRemainderJet (E i) l sign j
          (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms word z‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination sign j).scale j z).re)
        rw [(reads i).remainder l sign j _ word z]
        have extra : ∀ a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms \
            (old l sign j t ht matchAt).truncation.terms,
            ‖((wordSplits word).map fun uv => transitionWeightJet (Ec i) sign j a uv.1 z *
              ((Ec i).backgroundRaw l sign (PacketLabel.child j 0 a)).jet uv.2 z).sum‖ ≤
              D * Real.exp (-t.budget * (((T.test i).geometry.determination sign j).scale j z).re) := by
          intro a ha
          have above := (frameBackgroundMargin_added Src l sign j t (inSource t ht)
            (old l sign j t ht matchAt).truncation (old l sign j t ht matchAt).cutoff_positive a ha).2.1
          exact children l sign j t (inSource t ht) matchAt a (Finset.mem_sdiff.mp ha).1 above i word (hRS.2.2.1 hw) z hz
            ⟨time.1, base i _ time.2⟩ (late i _ time.2)
        have estimate := frameUniformBackground_source_estimate (old l sign j t ht matchAt) i word (hRI.2.2.1 hw) z hz
          ⟨time.1, base i _ time.2⟩ extra
        have card : (((sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms \
            (old l sign j t ht matchAt).truncation.terms).card : ℝ) ≤ N :=
          (show (((sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms \
              (old l sign j t ht matchAt).truncation.terms).card : ℝ) ≤
              ((sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms.card : ℝ) from by
            exact_mod_cast Finset.card_le_card Finset.sdiff_subset).trans (finite l sign j t (inSource t ht)).1
        exact estimate.trans (mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right card (zero_le_one.trans hD))) (Real.exp_nonneg _))
      zero_child := by
        intro i hj word hw z point
        rw [(reads i).raw, (reads i).background]
        exact (old l sign j t ht matchAt).zero_child i hj word (hRI.2.2.1 hw) z
          ⟨fringe i sign j point, (window i sign j point).1, base i _ (window i sign j point).2⟩ }
  refine ⟨H, K, hK, fun d hd => ?_, U, fun _ _ _ _ _ _ => rfl⟩
  rcases List.mem_append.mp hd with hd | hd
  · exact Bc.threshold_expressions d hd
  · exact names₀ d hd

#print axioms polynomialBackgrounds_of_context

end Hilbert16.CleanRoom.JointGrowth
