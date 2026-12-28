import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawTaylorRepresentatives
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorSources
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticDefectCalculus
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwning
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningAt
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.Retest.PrefixSupport
/-! # The defects of the raws of the analytic output

A raw of the output is a finite sum of derivatives of the holomorphic operation at the members'
zero-prefix tuple times products of the members' raws at the letters of the completed words. The
operation adds no defect: by the chain rule and the product rule, each independent defect of the
output's raw, at every derivative word, is a finite sum of jets of explicit smooth coefficients
times the defects of the members' zero prefixes and letters at the complementary sub-words. The
same identity holds for the defect along the path, since both sides are combinations of the
independent defects with the conjugate derivatives of the input.
Source: `04-calculus.tex:101–127,407–452,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped Topology BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

section Representatives

variable {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}

/-- A factor of a completed raw representative. -/
abbrev factorValue (R : CompletedRawTaylorRepresentative A sign d μ)
    (p : CompletedPrefixTaylorIndex A sign d μ) (q : Fin p.1.val.length) :
    ComplexSpace (n + k) → ℂ :=
  ((A.core (p.2.val q)).raw sign ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).value
    (R.factor p q)

/-- The coefficient of the defect of a zero-prefix coordinate in the defect of a completed raw. -/
def defectCoefZero (R : CompletedRawTaylorRepresentative A sign d μ) (f : ComplexSpace s → ℂ)
    (p : CompletedPrefixTaylorIndex A sign d μ) (i : Fin s) : ComplexSpace (n + k) → ℂ :=
  fun x => (1 / (p.1.val.length.factorial : ℂ)) *
    analyticCoordinateJet [i] (analyticCoordinateJet (List.ofFn p.2.val) f) (R.base.tuple x) *
    ∏ q, factorValue R p q x

/-- The coefficient of the defect of a letter in the defect of a completed raw. -/
def defectCoefFactor (R : CompletedRawTaylorRepresentative A sign d μ) (f : ComplexSpace s → ℂ)
    (p : CompletedPrefixTaylorIndex A sign d μ) (q : Fin p.1.val.length) :
    ComplexSpace (n + k) → ℂ :=
  fun x => (1 / (p.1.val.length.factorial : ℂ)) *
    analyticCoordinateJet (List.ofFn p.2.val) f (R.base.tuple x) *
    ∏ q' ∈ Finset.univ.erase q, factorValue R p q' x

theorem differentiableAt_of_smooth {d' : ℕ} {g : ComplexSpace d' → ℂ}
    {V : Set (ComplexSpace d')} (hV : IsOpen V) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g V)
    {x : ComplexSpace d'} (hx : x ∈ V) : DifferentiableAt ℝ g x :=
  (hg.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hx)

theorem defectCoefZero_smooth (R : CompletedRawTaylorRepresentative A sign d μ)
    {U : Set (ComplexSpace s)} {f : ComplexSpace s → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (p : CompletedPrefixTaylorIndex A sign d μ) (i : Fin s) :
    ContDiffOn ℝ (⊤ : ℕ∞) (defectCoefZero R f p i) (R.domain U) :=
  (contDiffOn_const.mul (coordinateJet_smooth
    (analyticCoordinateJet_on (List.ofFn p.2.val) hf) [i]
    (completed_tuple_smooth R U) (completed_tuple_mapsTo R U))).mul
    (contDiffOn_prod fun q _ => completed_factor_smooth R U p q)

theorem defectCoefFactor_smooth (R : CompletedRawTaylorRepresentative A sign d μ)
    {U : Set (ComplexSpace s)} {f : ComplexSpace s → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (p : CompletedPrefixTaylorIndex A sign d μ) (q : Fin p.1.val.length) :
    ContDiffOn ℝ (⊤ : ℕ∞) (defectCoefFactor R f p q) (R.domain U) :=
  (contDiffOn_const.mul (coordinateJet_smooth hf (List.ofFn p.2.val)
    (completed_tuple_smooth R U) (completed_tuple_mapsTo R U))).mul
    (contDiffOn_prod fun q' _ => completed_factor_smooth R U p q')

/-- **The defect of a completed raw value.** The operation adds no defect; the defect is the sum
of the coefficients times the defects of the zero-prefix coordinates and of the letters. -/
theorem inputDefect_completed_value (R : CompletedRawTaylorRepresentative A sign d μ)
    {U : Set (ComplexSpace s)} {f : ComplexSpace s → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (j : Fin (n + k)) {x : ComplexSpace (n + k)} (hx : x ∈ R.domain U) :
    inputDefect j (R.value f) x = ∑ p : CompletedPrefixTaylorIndex A sign d μ,
      ((∑ i, defectCoefZero R f p i x * inputDefect j (fun x => R.base.tuple x i) x) +
        ∑ q, defectCoefFactor R f p q x * inputDefect j (factorValue R p q) x) := by
  classical
  have hV := R.domain_open U
  have hyd : DifferentiableAt ℝ R.base.tuple x :=
    differentiableAt_pi.mpr fun i => differentiableAt_of_smooth hV (completed_tuple_smooth R U i) hx
  have hyU : R.base.tuple x ∈ U := completed_tuple_mapsTo R U hx
  have hjd : ∀ p : CompletedPrefixTaylorIndex A sign d μ, DifferentiableAt ℝ
      (fun x' => analyticCoordinateJet (List.ofFn p.2.val) f (R.base.tuple x')) x := fun p =>
    differentiableAt_of_smooth hV (coordinateJet_smooth hf _ (completed_tuple_smooth R U)
      (completed_tuple_mapsTo R U)) hx
  have hcd : ∀ p : CompletedPrefixTaylorIndex A sign d μ, DifferentiableAt ℝ
      (fun x' => (1 / (p.1.val.length.factorial : ℂ)) *
        analyticCoordinateJet (List.ofFn p.2.val) f (R.base.tuple x')) x := fun p =>
    (hjd p).const_mul _
  have hfd : ∀ p q, DifferentiableAt ℝ (factorValue R p q) x := fun p q =>
    differentiableAt_of_smooth hV (completed_factor_smooth R U p q) hx
  have hpd : ∀ p : CompletedPrefixTaylorIndex A sign d μ, DifferentiableAt ℝ
      (fun x' => ∏ q, factorValue R p q x') x := fun p =>
    differentiableAt_of_smooth hV (contDiffOn_prod fun q _ => completed_factor_smooth R U p q) hx
  have hh : ∀ p : CompletedPrefixTaylorIndex A sign d μ,
      DifferentiableAt ℂ (analyticCoordinateJet (List.ofFn p.2.val) f) (R.base.tuple x) :=
    fun p => (analyticCoordinateJet_on (List.ofFn p.2.val) hf _ hyU).differentiableAt
  have hval : R.value f = fun x' => ∑ p ∈ (Finset.univ : Finset (CompletedPrefixTaylorIndex A sign d μ)),
      (1 / (p.1.val.length.factorial : ℂ)) *
        analyticCoordinateJet (List.ofFn p.2.val) f (R.base.tuple x') *
        ∏ q, factorValue R p q x' := rfl
  rw [hval, inputDefect_sum j Finset.univ (fun p x' => (1 / (p.1.val.length.factorial : ℂ)) *
      analyticCoordinateJet (List.ofFn p.2.val) f (R.base.tuple x') * ∏ q, factorValue R p q x')
    (fun p _ => (hcd p).mul (hpd p))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inputDefect_mul j (hcd p) (hpd p), inputDefect_const_mul j _ (hjd p),
    inputDefect_comp j (hh p) hyd, inputDefect_prod j Finset.univ _ (fun q _ => hfd p q)]
  simp only [defectCoefZero, defectCoefFactor, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun q _ => by ring

/-- The jets of the defect of a completed raw value. -/
theorem jet_inputDefect_completed_value (R : CompletedRawTaylorRepresentative A sign d μ)
    {U : Set (ComplexSpace s)} {f : ComplexSpace s → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (j : Fin (n + k)) (w : List (ComplexDerivativeSlot (n + k))) {x : ComplexSpace (n + k)}
    (hx : x ∈ R.domain U) :
    complexIndependentJet w (inputDefect j (R.value f)) x =
      ∑ p : CompletedPrefixTaylorIndex A sign d μ,
        ((∑ i, ((wordSplits w).map fun uv =>
            complexIndependentJet uv.1 (defectCoefZero R f p i) x *
              complexIndependentJet uv.2 (inputDefect j (fun x => R.base.tuple x i)) x).sum) +
          ∑ q, ((wordSplits w).map fun uv =>
            complexIndependentJet uv.1 (defectCoefFactor R f p q) x *
              complexIndependentJet uv.2 (inputDefect j (factorValue R p q)) x).sum) := by
  classical
  have hV := R.domain_open U
  have hA : ∀ p i, ContDiffOn ℝ (⊤ : ℕ∞) (defectCoefZero R f p i) (R.domain U) :=
    fun p i => defectCoefZero_smooth R hf p i
  have hB : ∀ p q, ContDiffOn ℝ (⊤ : ℕ∞) (defectCoefFactor R f p q) (R.domain U) :=
    fun p q => defectCoefFactor_smooth R hf p q
  have hDy : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (inputDefect j (fun x => R.base.tuple x i)) (R.domain U) :=
    fun i => inputDefect_smooth hV (completed_tuple_smooth R U i) j
  have hDf : ∀ p q, ContDiffOn ℝ (⊤ : ℕ∞) (inputDefect j (factorValue R p q)) (R.domain U) :=
    fun p q => inputDefect_smooth hV (completed_factor_smooth R U p q) j
  have hT1 : ∀ p i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x' => defectCoefZero R f p i x' *
      inputDefect j (fun x => R.base.tuple x i) x') (R.domain U) := fun p i => (hA p i).mul (hDy i)
  have hT2 : ∀ p q, ContDiffOn ℝ (⊤ : ℕ∞) (fun x' => defectCoefFactor R f p q x' *
      inputDefect j (factorValue R p q) x') (R.domain U) := fun p q => (hB p q).mul (hDf p q)
  have hS1 : ∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (fun x' => ∑ i ∈ (Finset.univ : Finset (Fin s)),
      defectCoefZero R f p i x' * inputDefect j (fun x => R.base.tuple x i) x') (R.domain U) :=
    fun p => ContDiffOn.sum fun i _ => hT1 p i
  have hS2 : ∀ p : CompletedPrefixTaylorIndex A sign d μ, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x' => ∑ q ∈ (Finset.univ : Finset (Fin p.1.val.length)),
        defectCoefFactor R f p q x' * inputDefect j (factorValue R p q) x') (R.domain U) :=
    fun p => ContDiffOn.sum fun q _ => hT2 p q
  rw [jet_congr hV (fun x' hx' => inputDefect_completed_value R hf j hx') w hx,
    jet_sum hV _ _ (fun p _ => (hS1 p).add (hS2 p)) w hx]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [jet_add hV (hS1 p) (hS2 p) w hx, jet_sum hV _ _ (fun i _ => hT1 p i) w hx,
    jet_sum hV _ _ (fun q _ => hT2 p q) w hx]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact complexIndependentJet_mul_all_explicit w _ _ (R.domain U) hV
      (smooth_jets_differentiable _ _ hV (hA p i)) (smooth_jets_differentiable _ _ hV (hDy i)) x hx
  · refine Finset.sum_congr rfl fun q _ => ?_
    exact complexIndependentJet_mul_all_explicit w _ _ (R.domain U) hV
      (smooth_jets_differentiable _ _ hV (hB p q)) (smooth_jets_differentiable _ _ hV (hDf p q))
      x hx

end Representatives

section Algebra

theorem list_sum_mul_comm {κ β : Type} (K : Finset κ) (L : List β) (a : β → ℂ)
    (b : β → κ → ℂ) (u : κ → ℂ) :
    ∑ c ∈ K, (L.map fun t => a t * b t c).sum * u c =
      (L.map fun t => a t * ∑ c ∈ K, b t c * u c).sum := by
  induction L with
  | nil => simp
  | cons h L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih,
      Finset.mul_sum, mul_assoc]

theorem finset_list_sum_mul_comm {κ β ι : Type} (K : Finset κ) (I : Finset ι) (L : List β)
    (a : ι → β → ℂ) (b : ι → β → κ → ℂ) (u : κ → ℂ) :
    ∑ c ∈ K, (∑ i ∈ I, (L.map fun t => a i t * b i t c).sum) * u c =
      ∑ i ∈ I, (L.map fun t => a i t * ∑ c ∈ K, b i t c * u c).sum := by
  simp_rw [Finset.sum_mul]
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun i _ => list_sum_mul_comm K L (a i) (b i) u

theorem nested_sum_mul_comm {Pt : Type} [Fintype Pt] {ι : Type} [Fintype ι] {Q : Pt → Type}
    [∀ p, Fintype (Q p)] {κ : Type} [Fintype κ] {β : Type} (L : List β)
    (a1 : Pt → ι → β → ℂ) (b1 : Pt → ι → β → κ → ℂ) (a2 : ∀ p, Q p → β → ℂ)
    (b2 : ∀ p, Q p → β → κ → ℂ) (u : κ → ℂ) :
    ∑ c, (∑ p, ((∑ i, (L.map fun t => a1 p i t * b1 p i t c).sum) +
        ∑ q, (L.map fun t => a2 p q t * b2 p q t c).sum)) * u c =
      ∑ p, ((∑ i, (L.map fun t => a1 p i t * ∑ c, b1 p i t c * u c).sum) +
        ∑ q, (L.map fun t => a2 p q t * ∑ c, b2 p q t c * u c).sum) := by
  have h1 : ∀ c, (∑ p, ((∑ i, (L.map fun t => a1 p i t * b1 p i t c).sum) +
        ∑ q, (L.map fun t => a2 p q t * b2 p q t c).sum)) * u c =
      ∑ p, ((∑ i, (L.map fun t => a1 p i t * b1 p i t c).sum) * u c +
        (∑ q, (L.map fun t => a2 p q t * b2 p q t c).sum) * u c) := fun c => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => add_mul _ _ _
  rw [Finset.sum_congr rfl fun c _ => h1 c]
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_add_distrib]
  congr 1
  · exact finset_list_sum_mul_comm _ _ L (a1 p) (b1 p) u
  · exact finset_list_sum_mul_comm _ _ L (a2 p) (b2 p) u

end Algebra

section LiftedJets

variable {d' : ℕ}

/-- If the jets of a lifted evaluation at a point are the jets of a smooth function, so are its
independent defects the jets of the function's defect. -/
theorem liftedDefect_independent_of_jets {g : LiftedFunction Tag d'} {Dset : Set ℂ}
    {input : ℂ → ComplexSpace d'} (V : LiftedEvaluation g Dset input) {z : ℂ}
    {h : ComplexSpace d' → ℂ} {U : Set (ComplexSpace d')} (hU : IsOpen U)
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U) {x : ComplexSpace d'} (hx : x ∈ U)
    (hjet : ∀ w, V.jet w z = complexIndependentJet w h x)
    (w : List (ComplexDerivativeSlot d')) (c : Fin d') :
    liftedDefect V w (.independent c) z = complexIndependentJet w (inputDefect c h) x := by
  simp only [liftedDefect]
  rw [hjet, hjet, ← inputDefect_jet_comm hU hh c w x hx]
  rfl

end LiftedJets

section Evaluation

variable {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}

/-- **The defects of an output raw at one point.** At a point where the members cover their
zero prefix and the letters of the completed words of a label, at the determination of the
output's raw, and where the zero-prefix tuple lies in the operation's domain, there is a
representative of the output's raw whose zero-prefix tuple and letters have the members' jets
there. Each independent defect of the output's raw, at every derivative word, is the sum over the
completed words and the splittings of the word of the jets of the explicit coefficients times the
members' independent defects at the complementary sub-words. Along a holomorphic input the same
holds for the defects along the path. -/
theorem raw_defect_at (H : RegularOperation A B) (rm : Room A H.domain)
    (Eout : PacketEvaluation (core H rm) T) (Emem : ∀ i, PacketEvaluation (A.core i) T)
    (sign : Bool) (d : Fin (m + 1)) (α : Space d.val) {z : ℂ}
    (hzP : z ∈ Eout.domain sign ⟨d, α⟩)
    (hL : ∀ i (ν : Space d.val), ((Emem i).raw sign ⟨d, ν⟩).lift = (Eout.raw sign ⟨d, α⟩).lift)
    (hz0 : ∀ i, z ∈ (Emem i).domain sign ⟨d, 0⟩)
    (hzb : ∀ i, ∀ ν ∈ wordLetters A sign d α i,
      z ∈ (Emem i).domain sign ⟨d, exponentCoordinates d.val ν⟩)
    (hU0 : (fun i => ((Emem i).raw sign ⟨d, 0⟩).jet [] z) ∈ H.domain) :
    ∃ R : CompletedRawTaylorRepresentative A sign d α,
      T.input z ∈ R.domain H.domain ∧
      (∀ i w, complexIndependentJet w (fun x => R.base.tuple x i) (T.input z) =
        ((Emem i).raw sign ⟨d, 0⟩).jet w z) ∧
      (∀ p q w, complexIndependentJet w (factorValue R p q) (T.input z) =
        ((Emem (p.2.val q)).raw sign ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).jet w z) ∧
      (∀ (w : List (ComplexDerivativeSlot (n + k))) (c : Fin (n + k)),
        liftedDefect (Eout.raw sign ⟨d, α⟩) w (.independent c) z =
          ∑ p : CompletedPrefixTaylorIndex A sign d α,
            ((∑ i, ((wordSplits w).map fun uv =>
                complexIndependentJet uv.1 (defectCoefZero R H.value p i) (T.input z) *
                  liftedDefect ((Emem i).raw sign ⟨d, 0⟩) uv.2 (.independent c) z).sum) +
              ∑ q, ((wordSplits w).map fun uv =>
                complexIndependentJet uv.1 (defectCoefFactor R H.value p q) (T.input z) *
                  liftedDefect ((Emem (p.2.val q)).raw sign
                    ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩) uv.2 (.independent c) z).sum)) ∧
      (DifferentiableAt ℂ T.input z → ∀ w : List (ComplexDerivativeSlot (n + k)),
        liftedDefect (Eout.raw sign ⟨d, α⟩) w .path z =
          ∑ p : CompletedPrefixTaylorIndex A sign d α,
            ((∑ i, ((wordSplits w).map fun uv =>
                complexIndependentJet uv.1 (defectCoefZero R H.value p i) (T.input z) *
                  liftedDefect ((Emem i).raw sign ⟨d, 0⟩) uv.2 .path z).sum) +
              ∑ q, ((wordSplits w).map fun uv =>
                complexIndependentJet uv.1 (defectCoefFactor R H.value p q) (T.input z) *
                  liftedDefect ((Emem (p.2.val q)).raw sign
                    ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩) uv.2 .path z).sum)) := by
  classical
  let u0Sample (i : Fin s) := ((Emem i).raw sign ⟨d, 0⟩).sample_representative (hz0 i)
  let u0Rep (i : Fin s) := (u0Sample i).choose
  have u0Spec : ∀ i w, ((Emem i).raw sign ⟨d, 0⟩).jet w z = complexIndependentJet w
      (((A.core i).raw sign ⟨d, 0⟩).value (u0Rep i).representative) (T.input z) :=
    fun i => (u0Sample i).choose_spec
  let bSample (i : Fin s) (ν : Retest.FlagExponent d.val) (hν : ν ∈ wordLetters A sign d α i) :=
    ((Emem i).raw sign ⟨d, exponentCoordinates d.val ν⟩).sample_representative (hzb i ν hν)
  have bSpec : ∀ i ν hν w, ((Emem i).raw sign ⟨d, exponentCoordinates d.val ν⟩).jet w z =
      complexIndependentJet w (((A.core i).raw sign ⟨d, exponentCoordinates d.val ν⟩).value
        (bSample i ν hν).choose.representative) (T.input z) := fun i ν hν => (bSample i ν hν).choose_spec
  have harg : (fun i => (relift (u0Rep i) (hL i 0)).value) ∈ H.domain := by
    have h : (fun i => (relift (u0Rep i) (hL i 0)).value) =
        fun i => ((Emem i).raw sign ⟨d, 0⟩).jet [] z := funext fun i => (u0Spec i []).symm
    rw [h]
    exact hU0
  let PRep : RepresentativeAt ((core H rm).raw sign ⟨d, α⟩) (Eout.raw sign ⟨d, α⟩).lift (T.input z) :=
    Hilbert16.AnalyticOperations.OrdinaryData.completedRawTaylorSourceAt H sign d α _ (T.input z) (fun i => relift (u0Rep i) (hL i 0))
      (fun p q => relift (bSample (p.2.val q) (p.1.val.get q) (get_mem_wordLetters p q)).choose
        (hL _ _)) harg
  let R : CompletedRawTaylorRepresentative A sign d α := PRep.representative
  have hD0 : ∀ i (v : List (ComplexDerivativeSlot (n + k))) (c : Fin (n + k)),
      complexIndependentJet v (inputDefect c (fun x => R.base.tuple x i)) (T.input z) =
        liftedDefect ((Emem i).raw sign ⟨d, 0⟩) v (.independent c) z := fun i v c =>
    (liftedDefect_independent_of_jets ((Emem i).raw sign ⟨d, 0⟩)
      (((A.core i).raw sign ⟨d, 0⟩).domain_open _) (((A.core i).raw sign ⟨d, 0⟩).smooth _)
      (u0Rep i).contains (u0Spec i) v c).symm
  have hDq : ∀ (p : CompletedPrefixTaylorIndex A sign d α) (q : Fin p.1.val.length)
      (v : List (ComplexDerivativeSlot (n + k))) (c : Fin (n + k)),
      complexIndependentJet v (inputDefect c (factorValue R p q)) (T.input z) =
        liftedDefect ((Emem (p.2.val q)).raw sign
          ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩) v (.independent c) z := fun p q v c =>
    (liftedDefect_independent_of_jets ((Emem (p.2.val q)).raw sign
        ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩)
      (((A.core (p.2.val q)).raw sign _).domain_open _) (((A.core (p.2.val q)).raw sign _).smooth _)
      (bSample (p.2.val q) (p.1.val.get q) (get_mem_wordLetters p q)).choose.contains
      (bSpec (p.2.val q) (p.1.val.get q) (get_mem_wordLetters p q)) v c).symm
  have hind : ∀ (w : List (ComplexDerivativeSlot (n + k))) (c : Fin (n + k)),
      liftedDefect (Eout.raw sign ⟨d, α⟩) w (.independent c) z =
        ∑ p : CompletedPrefixTaylorIndex A sign d α,
          ((∑ i, ((wordSplits w).map fun uv =>
              complexIndependentJet uv.1 (defectCoefZero R H.value p i) (T.input z) *
                liftedDefect ((Emem i).raw sign ⟨d, 0⟩) uv.2 (.independent c) z).sum) +
            ∑ q, ((wordSplits w).map fun uv =>
              complexIndependentJet uv.1 (defectCoefFactor R H.value p q) (T.input z) *
                liftedDefect ((Emem (p.2.val q)).raw sign
                  ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩) uv.2 (.independent c) z).sum) := by
    intro w c
    refine (liftedDefect_independent_eq (Eout.raw sign ⟨d, α⟩) hzP PRep w c).trans ?_
    refine (jet_inputDefect_completed_value R H.analytic c w PRep.contains).trans ?_
    simp only [hD0, hDq]
  refine ⟨R, PRep.contains, fun i w => (u0Spec i w).symm,
    fun p q w => (bSpec (p.2.val q) (p.1.val.get q) (get_mem_wordLetters p q) w).symm, hind,
    fun hinput w => ?_⟩
  rw [liftedDefect_path_eq (Eout.raw sign ⟨d, α⟩) (Eout.domain_open sign ⟨d, α⟩) hzP hinput w]
  simp only [hind w]
  rw [nested_sum_mul_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine List.map_congr_left fun uv _ => ?_
    rw [liftedDefect_path_eq ((Emem i).raw sign ⟨d, 0⟩) ((Emem i).domain_open sign ⟨d, 0⟩)
      (hz0 i) hinput uv.2]
  · refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    refine List.map_congr_left fun uv _ => ?_
    rw [liftedDefect_path_eq ((Emem (p.2.val q)).raw sign
        ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩)
      ((Emem (p.2.val q)).domain_open sign _)
      (hzb _ _ (get_mem_wordLetters p q)) hinput uv.2]

end Evaluation

#print axioms inputDefect_completed_value
#print axioms jet_inputDefect_completed_value
#print axioms nested_sum_mul_comm
#print axioms raw_defect_at

end Hilbert16.CleanRoom.PositiveAnalytic
