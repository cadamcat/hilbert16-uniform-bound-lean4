import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AngularControlTransport
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftSubRooms
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthSubRooms
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OutputEstimatesPendingRooms
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.Separation.CollarDefects
/-!
# Analytic legs for the polynomial output core

Mathematical content: the three analytic `PacketData` fields (`estimates`,
`independent_tests`, `compatible_extension`) for the finite polynomial output
core `polyPacketCore A p` (see `04-calculus.tex:245–313`), stated against an
arbitrary planned-request parameter supplied by the output-core owner.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
variable {C : PacketCore Tag F n b} {s : ℕ} {A : PacketTuple C s}
  {p : PacketPolynomial s}
variable (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (polyPacketCore A p) R)
variable (D : PacketData C)

/-- The three analytic `PacketData` legs for the polynomial output core,
against an arbitrary planned-request parameter: differentiated response
existence for every controlled family, independent anchor tests for every
target sequence, and compatible enlargement for every later request. -/
def polyOutputEstimatesStatement : Prop :=
  (∀ (R : PacketRequest m n k b) (ι : Type)
    (Atests : ControlledPacketTests F b (plan R).working ι),
    Atests.Covers (plan R).comparisons →
    ∀ E : ∀ i, PacketEvaluation (polyPacketCore A p) (Atests.test i),
      Nonempty (PacketResponse Atests E))
  ∧ (∀ (R : PacketRequest m n k b)
    (targets : PacketTargets (polyPacketCore A p) (plan R).working),
    Nonempty (IndependentAnchorTests targets (plan R).comparisons))
  ∧ (∀ (R R' : PacketRequest m n k b),
    LaterRequestExtension (plan R).working (plan R').working →
    ∀ (ι : Type) (Atests : ControlledPacketTests F b (plan R).working ι)
      (E : ∀ i, PacketEvaluation (polyPacketCore A p) (Atests.test i))
      (Atests' : ControlledPacketTests F b (plan R').working ι)
      (E' : ∀ i, PacketEvaluation (polyPacketCore A p) (Atests'.test i)),
      Atests'.Covers (plan R').comparisons →
      (∀ i, (Atests.test i).SameInputs (Atests'.test i)) →
      (∀ i sign j, (E i).lift sign j = (E' i).lift sign j) →
      (∀ i sign j, j ∈ (plan R).working.retainedJoins →
        (Atests'.test i).geometry.epsilon j = (Atests.test i).geometry.epsilon j ∧
        (∀ u, ((Atests'.test i).geometry.room sign j).start < u →
          ((Atests.test i).geometry.room sign j).start < u →
          ((Atests'.test i).geometry.room sign j).good u =
            ((Atests.test i).geometry.room sign j).good u) ∧
        ((Atests'.test i).geometry.room sign j).collar ⊆
          ((Atests.test i).geometry.room sign j).collar) →
      Nonempty (CompatiblePacketEnlargement Atests E Atests' E'))

/-- The output core retains the input base backgrounds, logarithms, lift,
free domain and cutoff data definitionally. -/
theorem polyOutputCore_backgroundAtlas :
    (polyPacketCore A p).backgroundAtlas = C.backgroundAtlas := rfl

theorem polyOutputCore_background :
    (polyPacketCore A p).background = C.background := rfl

theorem polyOutputCore_logarithm :
    (polyPacketCore A p).logarithm = C.logarithm := rfl

theorem polyOutputCore_realLift :
    (polyPacketCore A p).realLift = C.realLift := rfl

theorem polyOutputCore_freeDomain :
    (polyPacketCore A p).freeDomain = C.freeDomain := rfl

/-- The output real domain is contained in the base real domain. -/
theorem polyOutputCore_realDomain_subset :
    (polyPacketCore A p).realDomain ⊆ C.realDomain :=
  polyRealDomain_subset A

/-- Fiber-sublabel step for the fixed output polynomial: same band, fiber
sub-prefixes through polynomial-built families (exactly the labels the
product transfer visits at multiplication nodes). -/
def polyFiberSublabel (A : PacketTuple C s)
    (sign : Bool) (α β : PacketLabel m) : Prop :=
  ∃ (f g : PacketPolynomial s)
    (fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign α.1 α.2),
    β = ⟨α.1, fib.val.1⟩ ∨ β = ⟨α.1, fib.val.2⟩

/-- Prefix-level fiber step at a fixed band (band form kept by
construction, so no label destructuring is ever needed). -/
def polyFiberStep (A : PacketTuple C s)
    (sign : Bool) (j : Fin m) (α : Space j.val) (sub : Space j.val) : Prop :=
  ∃ (f g : PacketPolynomial s)
    (fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
      sign j.castSucc α),
    sub = fib.val.1 ∨ sub = fib.val.2

/-- Reflexive-transitive prefix closure under fiber steps at one band. -/
inductive FiberPrefixClosure (A : PacketTuple C s)
    (sign : Bool) (j : Fin m) (α : Space j.val) : Space j.val → Prop where
  | refl : FiberPrefixClosure A sign j α α
  | step : ∀ {sub sub' : Space j.val},
      FiberPrefixClosure A sign j α sub → polyFiberStep A sign j sub sub' →
        FiberPrefixClosure A sign j α sub'

/-- Prefix steps are label steps (band and prefix projections agree
definitionally). -/
theorem polyFiberStep_sublabel (A : PacketTuple C s)
    (sign : Bool) (j : Fin m) {sub sub' : Space j.val}
    (h : polyFiberStep A sign j sub sub') :
    polyFiberSublabel A sign ⟨j.castSucc, sub⟩ ⟨j.castSucc, sub'⟩ := by
  obtain ⟨f, g, fib, hfib⟩ := h
  refine ⟨f, g, fib, ?_⟩
  rcases hfib with h | h
  · exact Or.inl (congrArg (fun t => (⟨j.castSucc, t⟩ : PacketLabel m)) h)
  · exact Or.inr (congrArg (fun t => (⟨j.castSucc, t⟩ : PacketLabel m)) h)

/-- Compatibility between the output plan and the input plans enabling
transfer (v2, refinement-based per owner direction): each input working is
refined by the output working (so Q tests transport down forgetfully);
comparisons cover all input comparisons; every Leibniz subword of an
output derivative demand lies in the input derivative scope (with
`Sublist.refl` this keeps output demands inside input scope). -/
structure PolyOutputCompatible : Prop where
  refine_C : ∀ R : PacketRequest m n k b,
    (D.plan R).working.Refines (plan R).working
  refine_input : ∀ (R : PacketRequest m n k b) (i : Fin s),
    ((A.data i).plan R).working.Refines (plan R).working
  comparisons_C : ∀ (R : PacketRequest m n k b) (e : RateExpression m),
    e ∈ (D.plan R).comparisons → e ∈ (plan R).comparisons
  comparisons_input : ∀ (R : PacketRequest m n k b) (i : Fin s)
    (e : RateExpression m),
    e ∈ ((A.data i).plan R).comparisons → e ∈ (plan R).comparisons
  derivatives_sub_C : ∀ (R : PacketRequest m n k b)
    (w : List (ComplexDerivativeSlot (n + k))),
    w ∈ (plan R).working.derivatives →
    ∀ u : List (ComplexDerivativeSlot (n + k)),
    u.Sublist w → u ∈ (D.plan R).working.derivatives
  derivatives_sub_input : ∀ (R : PacketRequest m n k b) (i : Fin s)
    (w : List (ComplexDerivativeSlot (n + k))),
    w ∈ (plan R).working.derivatives →
    ∀ u : List (ComplexDerivativeSlot (n + k)),
    u.Sublist w → u ∈ ((A.data i).plan R).working.derivatives
  /-- Taylor orders agree across plans (family transport reuses
  order-indexed background data verbatim; restriction to a smaller degree
  is impossible with a fixed constant, so this equality is necessary).
  Jet orders need only dominate (ordinary transport consumes `≤`). -/
  taylor_eq_C : ∀ R : PacketRequest m n k b,
    (plan R).working.taylorOrder = (D.plan R).working.taylorOrder
  taylor_eq_input : ∀ (R : PacketRequest m n k b) (i : Fin s),
    (plan R).working.taylorOrder = ((A.data i).plan R).working.taylorOrder
  jet_le_C : ∀ R : PacketRequest m n k b,
    (D.plan R).working.jetOrder ≤ (plan R).working.jetOrder
  jet_le_input : ∀ (R : PacketRequest m n k b) (i : Fin s),
    ((A.data i).plan R).working.jetOrder ≤ (plan R).working.jetOrder
  /-- Output labels lie in the input label sets (co-hypothesis, house-style:
  all plans keep the request labels; the output additionally carries
  transition children, so this is conditional like `taylor_eq`). Needed to
  apply input response bounds at output-requested (band and fiber) labels. -/
  labels_sub_C : ∀ (R : PacketRequest m n k b) (sign : Bool)
    (α : PacketLabel m),
    (sign, α) ∈ (plan R).working.labels →
      (sign, α) ∈ (D.plan R).working.labels
  labels_sub_input : ∀ (R : PacketRequest m n k b) (e : Fin s)
    (sign : Bool) (α : PacketLabel m),
    (sign, α) ∈ (plan R).working.labels →
      (sign, α) ∈ (((A.data e).plan R).working.labels)
  /-- Input labels are closed under polynomial fiber steps (co-hypothesis:
  the transfer visits same-band fiber sublabels at product nodes; input
  plans/responses are opaque, so this is conditional like `labels_sub`). -/
  fiber_closed_input : ∀ (R : PacketRequest m n k b) (e : Fin s)
    (sign : Bool) (α β : PacketLabel m),
    (sign, α) ∈ (((A.data e).plan R).working.labels) →
      polyFiberSublabel A sign α β →
        (sign, β) ∈ (((A.data e).plan R).working.labels)
  /-- Output transitions lie in the input transition lists (co-hypothesis,
  house-style like `labels_sub`: refinement gives the reverse inclusion).
  Needed to apply input `UniformTransition` bounds at output requests. -/
  transitions_sub_C : ∀ (R : PacketRequest m n k b)
    (t : TransitionRequest m),
    t ∈ (plan R).working.transitions →
      t ∈ (D.plan R).working.transitions
  transitions_sub_input : ∀ (R : PacketRequest m n k b) (e : Fin s)
    (t : TransitionRequest m),
    t ∈ (plan R).working.transitions →
      t ∈ (((A.data e).plan R).working.transitions)
  /-- Truncation cutoffs agree between the output plan and the input plans
  at shared transition requests (terms then derive from the respective
  trees via `exact_terms`). Needed to assemble output transition
  remainders from input remainders in the sum/product rules. -/
  trunc_cutoff_C : ∀ (R : PacketRequest m n k b)
    (t : TransitionRequest m)
    (ht : t ∈ (plan R).working.transitions)
    (ht' : t ∈ (D.plan R).working.transitions),
    ((plan R).truncation t ht).cutoff = (((D.plan R).truncation t ht').cutoff)
  trunc_cutoff_input : ∀ (R : PacketRequest m n k b) (e : Fin s)
    (t : TransitionRequest m)
    (ht : t ∈ (plan R).working.transitions)
    (ht' : t ∈ (((A.data e).plan R).working.transitions)),
    ((plan R).truncation t ht).cutoff = ((((A.data e).plan R).truncation t ht').cutoff)
  /-- Truncation cutoffs are positive (satisfiable jointly with
  `deeper` and cutoff agreement via `max(budget, input-cutoff, 0) + 1`).
  Needed so the zero child lies in every truncation (const subterms and
  constant parts of remainders cancel exactly rather than leaving a
  non-small constant). -/
  trunc_cutoff_pos : ∀ (R : PacketRequest m n k b)
    (t : TransitionRequest m)
    (ht : t ∈ (plan R).working.transitions),
    0 < ((plan R).truncation t ht).cutoff

/-- Closure members lie in fiber-closed input label sets. -/
theorem fiberPrefixMem_closed (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b}
    (e : Fin s)
    (sign' : Bool) (j : Fin m) (α : Space j.val)
    (hlabTop : (sign', ⟨j.castSucc, α⟩) ∈ (((A.data e).plan R).working.labels)) :
    ∀ sub : Space j.val,
      FiberPrefixClosure A sign' j α sub →
        (sign', ⟨j.castSucc, sub⟩) ∈ (((A.data e).plan R).working.labels) := by
  intro sub hcl
  induction hcl with
  | refl => exact hlabTop
  | step _ h2 IH =>
    exact compat.fiber_closed_input R e sign' _ _
      IH (polyFiberStep_sublabel A sign' j h2)

/-- Explicit constant for the polynomial growth bound, by recursion. -/
def polyBoundC : PacketPolynomial s → ℝ
  | .constant z => max 1 ‖z‖
  | .input _ => 1
  | .add f g => polyBoundC f + polyBoundC g
  | .mul f g => polyBoundC f * polyBoundC g

/-- Explicit exponent for the polynomial growth bound, by recursion. -/
def polyBoundD : PacketPolynomial s → ℕ
  | .constant _ => 0
  | .input _ => 1
  | .add f g => max (polyBoundD f) (polyBoundD g)
  | .mul f g => polyBoundD f + polyBoundD g

/-- The growth constant is at least one. -/
theorem polyBoundC_ge_one (p : PacketPolynomial s) : 1 ≤ polyBoundC p := by
  induction p with
  | constant z => simp only [polyBoundC]; exact le_max_left 1 ‖z‖
  | input _ => simp only [polyBoundC]; exact le_refl 1
  | add f g ihf ihg =>
    simp only [polyBoundC]
    have h1 : (0 : ℝ) ≤ polyBoundC g := by linarith [ihg]
    linarith [ihf, h1]
  | mul f g ihf ihg =>
    simp only [polyBoundC]
    have h1 : (0 : ℝ) ≤ polyBoundC f := by linarith [ihf]
    have h2 : (0 : ℝ) ≤ polyBoundC g := by linarith [ihg]
    nlinarith [ihf, ihg, h1, h2]

/-- Finite polynomial evaluation is bounded by an explicit constant times a
power of one plus the sum of input norms (manuscript sum/product rules). -/
theorem polyEval_norm_le (p : PacketPolynomial s) (x : Fin s → ℂ) :
    ‖p.eval x‖ ≤ polyBoundC p * (1 + ∑ i, ‖x i‖) ^ polyBoundD p := by
  induction p with
  | constant z =>
    simp only [PacketPolynomial.eval, polyBoundC, polyBoundD, pow_zero, mul_one]
    exact le_max_right 1 ‖z‖
  | input i =>
    simp only [PacketPolynomial.eval, polyBoundC, polyBoundD, pow_one]
    have hle : ‖x i‖ ≤ ∑ j, ‖x j‖ := Finset.single_le_sum
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    linarith [hle]
  | add f g ihf ihg =>
    simp only [PacketPolynomial.eval, polyBoundC, polyBoundD] at *
    have hbase : (1 : ℝ) ≤ 1 + ∑ i, ‖x i‖ := by
      have hsum : (0 : ℝ) ≤ ∑ i, ‖x i‖ :=
        Finset.sum_nonneg fun j _ => norm_nonneg _
      linarith
    have hf : (1 + ∑ i, ‖x i‖) ^ polyBoundD f ≤
        (1 + ∑ i, ‖x i‖) ^ max (polyBoundD f) (polyBoundD g) :=
      pow_le_pow_right₀ hbase (Nat.le_max_left _ _)
    have hg : (1 + ∑ i, ‖x i‖) ^ polyBoundD g ≤
        (1 + ∑ i, ‖x i‖) ^ max (polyBoundD f) (polyBoundD g) :=
      pow_le_pow_right₀ hbase (Nat.le_max_right _ _)
    have hCf : (0 : ℝ) ≤ polyBoundC f := by
      have := polyBoundC_ge_one (s := s) f; linarith
    have hCg : (0 : ℝ) ≤ polyBoundC g := by
      have := polyBoundC_ge_one (s := s) g; linarith
    have hf' : polyBoundC f * (1 + ∑ i, ‖x i‖) ^ polyBoundD f ≤
        polyBoundC f * (1 + ∑ i, ‖x i‖) ^ max (polyBoundD f) (polyBoundD g) :=
      mul_le_mul_of_nonneg_left hf hCf
    have hg' : polyBoundC g * (1 + ∑ i, ‖x i‖) ^ polyBoundD g ≤
        polyBoundC g * (1 + ∑ i, ‖x i‖) ^ max (polyBoundD f) (polyBoundD g) :=
      mul_le_mul_of_nonneg_left hg hCg
    calc ‖f.eval x + g.eval x‖ ≤ ‖f.eval x‖ + ‖g.eval x‖ := norm_add_le _ _
      _ ≤ polyBoundC f * (1 + ∑ i, ‖x i‖) ^ polyBoundD f +
          (polyBoundC g * (1 + ∑ i, ‖x i‖) ^ polyBoundD g) := by
            exact add_le_add ihf ihg
      _ ≤ polyBoundC f * (1 + ∑ i, ‖x i‖) ^ max (polyBoundD f) (polyBoundD g) +
          (polyBoundC g * (1 + ∑ i, ‖x i‖) ^ max (polyBoundD f) (polyBoundD g)) := by
            exact add_le_add hf' hg'
      _ = (polyBoundC f + polyBoundC g) *
          (1 + ∑ i, ‖x i‖) ^ max (polyBoundD f) (polyBoundD g) := by ring
  | mul f g ihf ihg =>
    simp only [PacketPolynomial.eval, polyBoundC, polyBoundD] at *
    have hCf : (0 : ℝ) ≤ polyBoundC f * (1 + ∑ i, ‖x i‖) ^ polyBoundD f := by
      apply mul_nonneg _ (pow_nonneg _ _)
      · have := polyBoundC_ge_one (s := s) f; linarith
      · have hsum : (0 : ℝ) ≤ ∑ i, ‖x i‖ :=
          Finset.sum_nonneg fun j _ => norm_nonneg _
        linarith
    calc ‖f.eval x * g.eval x‖ = ‖f.eval x‖ * ‖g.eval x‖ := norm_mul _ _
      _ ≤ (polyBoundC f * (1 + ∑ i, ‖x i‖) ^ polyBoundD f) *
          (polyBoundC g * (1 + ∑ i, ‖x i‖) ^ polyBoundD g) :=
            mul_le_mul ihf ihg (norm_nonneg _) hCf
      _ = (polyBoundC f * polyBoundC g) *
          (1 + ∑ i, ‖x i‖) ^ (polyBoundD f + polyBoundD g) := by
            rw [pow_add]; ring

/-- `logPlusNorm` form of the polynomial growth bound: at most an explicit
constant plus degree times `log (1 + M)`. -/
theorem polyLogPlusNorm_le (p : PacketPolynomial s) (x : Fin s → ℂ) :
    logPlusNorm (p.eval x) ≤ Real.log (polyBoundC p) +
      polyBoundD p * Real.log (1 + ∑ i, ‖x i‖) := by
  have hC1 : (1 : ℝ) ≤ polyBoundC p := polyBoundC_ge_one p
  have hCpos : (0 : ℝ) < polyBoundC p := by linarith
  have hsum : (0 : ℝ) ≤ ∑ i, ‖x i‖ :=
    Finset.sum_nonneg fun j _ => norm_nonneg _
  have hbase1 : (1 : ℝ) ≤ 1 + ∑ i, ‖x i‖ := by linarith
  have hpow1 : (1 : ℝ) ≤ (1 + ∑ i, ‖x i‖) ^ polyBoundD p :=
    one_le_pow₀ hbase1
  have hRHS1 : (1 : ℝ) ≤ polyBoundC p * (1 + ∑ i, ‖x i‖) ^ polyBoundD p := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ polyBoundC p * (1 + ∑ i, ‖x i‖) ^ polyBoundD p :=
        mul_le_mul hC1 hpow1 (by norm_num) (by linarith)
  have hmax : max 1 ‖p.eval x‖ ≤ polyBoundC p * (1 + ∑ i, ‖x i‖) ^ polyBoundD p := by
    apply max_le hRHS1
    exact polyEval_norm_le p x
  have hmaxpos : (0 : ℝ) < max 1 ‖p.eval x‖ := by
    linarith [le_max_left (1 : ℝ) ‖p.eval x‖]
  have hRHSpos : (0 : ℝ) < polyBoundC p * (1 + ∑ i, ‖x i‖) ^ polyBoundD p := by
    linarith [hRHS1]
  calc logPlusNorm (p.eval x) = Real.log (max 1 ‖p.eval x‖) := rfl
    _ ≤ Real.log (polyBoundC p * (1 + ∑ i, ‖x i‖) ^ polyBoundD p) :=
        Real.log_le_log hmaxpos hmax
    _ = Real.log (polyBoundC p) + polyBoundD p * Real.log (1 + ∑ i, ‖x i‖) := by
        rw [Real.log_mul (ne_of_gt hCpos)
          (ne_of_gt (pow_pos (by linarith) _)), Real.log_pow]

/-- Products of `1 + ·` over nonnegative terms are at least one. -/
theorem one_le_prod_one_add {ι : Type*} (t : Finset ι) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) : 1 ≤ ∏ i ∈ t, (1 + a i) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert j t hj ih =>
    have h1j : (1 : ℝ) ≤ 1 + a j := by have := ha j; linarith
    have h := mul_le_mul h1j ih (by norm_num) (by linarith : (0:ℝ) ≤ 1 + a j)
    simpa [Finset.prod_insert hj] using h

/-- Auxiliary product bound: `1 + ∑ ≤ ∏ (1 + ·)` for nonnegative terms. -/
theorem one_add_sum_le_prod {ι : Type*} (t : Finset ι) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i ∈ t, a i ≤ ∏ i ∈ t, (1 + a i) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert j t hj ih =>
    have hprod1 : (1 : ℝ) ≤ ∏ i ∈ t, (1 + a i) :=
      one_le_prod_one_add t a ha
    have hPnn : (0 : ℝ) ≤ ∏ i ∈ t, (1 + a i) := by
      apply Finset.prod_nonneg
      intro i _
      have := ha i; linarith
    have hajt : (0 : ℝ) ≤ a j := ha j
    have h1j : (1 : ℝ) ≤ 1 + a j := by linarith
    have hle2 : a j ≤ a j * ∏ i ∈ t, (1 + a i) := by
      have h := mul_le_mul (le_refl (a j)) hprod1 (by norm_num) hajt
      simpa using h
    have hle3 : ∏ i ∈ t, (1 + a i) ≤ (1 + a j) * ∏ i ∈ t, (1 + a i) := by
      have h := mul_le_mul h1j (le_refl _) hPnn (by linarith)
      simpa using h
    have ih' := ih
    have hsum : (1 : ℝ) + ∑ i ∈ insert j t, a i =
        (1 + ∑ i ∈ t, a i) + a j := by
      rw [Finset.sum_insert hj]; ring
    have hprod : ∏ i ∈ insert j t, (1 + a i) =
        (1 + a j) * ∏ i ∈ t, (1 + a i) := by
      rw [Finset.prod_insert hj]
    nlinarith [ih', hprod1, hajt, hle2, hle3]

/-- Decompose `log (1 + M)` into a polynomial-size constant plus input
`logPlusNorm` bounds (for controlled-family uniformity). -/
theorem polyLogSum_le (x : Fin s → ℂ) :
    Real.log (1 + ∑ i, ‖x i‖) ≤ (s : ℝ) * Real.log 2 + ∑ i, logPlusNorm (x i) := by
  classical
  have ha : ∀ i : Fin s, (0 : ℝ) ≤ ‖x i‖ := fun i => norm_nonneg _
  have h1Mpos : (0 : ℝ) < 1 + ∑ i, ‖x i‖ := by
    have hsum : (0 : ℝ) ≤ ∑ i, ‖x i‖ :=
      Finset.sum_nonneg fun j _ => norm_nonneg _
    linarith
  have hprod := one_add_sum_le_prod Finset.univ (fun i => ‖x i‖) ha
  have hprod' : 1 + ∑ i, ‖x i‖ ≤ ∏ i, (1 + ‖x i‖) := hprod
  have hlogprod : Real.log (1 + ∑ i, ‖x i‖) ≤ ∑ i, Real.log (1 + ‖x i‖) := by
    have hpos : ∀ i ∈ (Finset.univ : Finset (Fin s)), (0:ℝ) < 1 + ‖x i‖ := by
      intro i _
      have := ha i; linarith
    have heq : Real.log (∏ i, (1 + ‖x i‖)) = ∑ i, Real.log (1 + ‖x i‖) :=
      Real.log_prod (fun i _ => ne_of_gt (hpos i (Finset.mem_univ i)))
    calc Real.log (1 + ∑ i, ‖x i‖) ≤ Real.log (∏ i, (1 + ‖x i‖)) :=
          Real.log_le_log h1Mpos hprod'
      _ = ∑ i, Real.log (1 + ‖x i‖) := heq
  have hterm : ∀ i : Fin s, Real.log (1 + ‖x i‖) ≤ Real.log 2 + logPlusNorm (x i) := by
    intro i
    have hPi : (1 : ℝ) ≤ max 1 ‖x i‖ := le_max_left 1 ‖x i‖
    have hPpos : (0 : ℝ) < max 1 ‖x i‖ := by linarith
    have hle : (1 : ℝ) + ‖x i‖ ≤ 2 * max 1 ‖x i‖ := by
      have h1 : ‖x i‖ ≤ max 1 ‖x i‖ := le_max_right 1 ‖x i‖
      linarith [h1, hPi]
    have h12pos : (0 : ℝ) < 1 + ‖x i‖ := by
      have := ha i; linarith
    calc Real.log (1 + ‖x i‖) ≤ Real.log (2 * max 1 ‖x i‖) :=
          Real.log_le_log h12pos hle
      _ = Real.log 2 + logPlusNorm (x i) := by
          rw [Real.log_mul (by norm_num) (ne_of_gt hPpos)]; rfl
  calc Real.log (1 + ∑ i, ‖x i‖) ≤ ∑ i, Real.log (1 + ‖x i‖) := hlogprod
    _ ≤ ∑ i, (Real.log 2 + logPlusNorm (x i)) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (s : ℝ) * Real.log 2 + ∑ i, logPlusNorm (x i) := by
        rw [Finset.sum_add_distrib]
        congr 1
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Combined uniform bound: output `logPlusNorm` is controlled by an explicit
polynomial constant plus degree times input `logPlusNorm` sums. -/
theorem polyLogPlusNorm_input_le (p : PacketPolynomial s) (x : Fin s → ℂ) :
    logPlusNorm (p.eval x) ≤ Real.log (polyBoundC p) +
      polyBoundD p * ((s : ℝ) * Real.log 2 + ∑ i, logPlusNorm (x i)) := by
  have h1 := polyLogPlusNorm_le p x
  have h2 := polyLogSum_le x
  have hd : (0 : ℝ) ≤ (polyBoundD p : ℝ) := Nat.cast_nonneg _
  have h3 : (polyBoundD p : ℝ) * Real.log (1 + ∑ i, ‖x i‖) ≤
      (polyBoundD p : ℝ) * ((s : ℝ) * Real.log 2 + ∑ i, logPlusNorm (x i)) :=
    mul_le_mul_of_nonneg_left h2 hd
  linarith [h1, h3]

/-- Single-step add rule for independent jets: differentiating a pointwise sum
splits, provided the rest-jets already split. -/
theorem complexIndependentJet_add_cons {d : ℕ} (slot : ComplexDerivativeSlot d)
    (rest : List (ComplexDerivativeSlot d)) (f g : ComplexSpace d → ℂ)
    (x : ComplexSpace d)
    (hf : DifferentiableAt ℝ (complexIndependentJet rest f) x)
    (hg : DifferentiableAt ℝ (complexIndependentJet rest g) x)
    (hfg : ∀ y, complexIndependentJet rest (fun z => f z + g z) y
      = complexIndependentJet rest f y + complexIndependentJet rest g y) :
    complexIndependentJet (slot :: rest) (fun z => f z + g z) x
      = complexIndependentJet (slot :: rest) f x
        + complexIndependentJet (slot :: rest) g x := by
  have hfun : complexIndependentJet rest (fun z => f z + g z)
      = fun y => complexIndependentJet rest f y + complexIndependentJet rest g y :=
    funext hfg
  show fderiv ℝ (complexIndependentJet rest (fun z => f z + g z)) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1))
    = fderiv ℝ (complexIndependentJet rest f) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1))
    + fderiv ℝ (complexIndependentJet rest g) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1))
  rw [hfun, fderiv_fun_add hf hg, add_apply]

/-- Single-step product (Leibniz) rule for independent jets. -/
theorem complexIndependentJet_mul_cons {d : ℕ} (slot : ComplexDerivativeSlot d)
    (rest : List (ComplexDerivativeSlot d)) (f g : ComplexSpace d → ℂ)
    (x : ComplexSpace d)
    (hf : DifferentiableAt ℝ (complexIndependentJet rest f) x)
    (hg : DifferentiableAt ℝ (complexIndependentJet rest g) x)
    (hfg : ∀ y, complexIndependentJet rest (fun z => f z * g z) y
      = complexIndependentJet rest f y * complexIndependentJet rest g y) :
    complexIndependentJet (slot :: rest) (fun z => f z * g z) x
      = complexIndependentJet (slot :: rest) f x * complexIndependentJet rest g x
        + complexIndependentJet rest f x * complexIndependentJet (slot :: rest) g x := by
  have hfun : complexIndependentJet rest (fun z => f z * g z)
      = fun y => complexIndependentJet rest f y * complexIndependentJet rest g y :=
    funext hfg
  show fderiv ℝ (complexIndependentJet rest (fun z => f z * g z)) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1))
    = fderiv ℝ (complexIndependentJet rest f) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1))
      * complexIndependentJet rest g x
    + complexIndependentJet rest f x * fderiv ℝ (complexIndependentJet rest g) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1))
  rw [hfun, fderiv_fun_mul hf hg]
  show (complexIndependentJet rest f x • fderiv ℝ (complexIndependentJet rest g) x
    + complexIndependentJet rest g x • fderiv ℝ (complexIndependentJet rest f) x)
    (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
  rw [add_apply]
  show complexIndependentJet rest f x
      • fderiv ℝ (complexIndependentJet rest g) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1))
    + complexIndependentJet rest g x
      • fderiv ℝ (complexIndependentJet rest f) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
  rw [smul_eq_mul, smul_eq_mul]
  ring

/-- Norm form of the single-step add rule (for growth transfer). -/
theorem complexIndependentJet_add_cons_norm {d : ℕ} (slot : ComplexDerivativeSlot d)
    (rest : List (ComplexDerivativeSlot d)) (f g : ComplexSpace d → ℂ)
    (x : ComplexSpace d)
    (hf : DifferentiableAt ℝ (complexIndependentJet rest f) x)
    (hg : DifferentiableAt ℝ (complexIndependentJet rest g) x)
    (hfg : ∀ y, complexIndependentJet rest (fun z => f z + g z) y
      = complexIndependentJet rest f y + complexIndependentJet rest g y) :
    ‖complexIndependentJet (slot :: rest) (fun z => f z + g z) x‖
      ≤ ‖complexIndependentJet (slot :: rest) f x‖
        + ‖complexIndependentJet (slot :: rest) g x‖ := by
  rw [complexIndependentJet_add_cons slot rest f g x hf hg hfg]
  exact norm_add_le _ _

/-- Norm form of the single-step Leibniz rule (for growth transfer). -/
theorem complexIndependentJet_mul_cons_norm {d : ℕ} (slot : ComplexDerivativeSlot d)
    (rest : List (ComplexDerivativeSlot d)) (f g : ComplexSpace d → ℂ)
    (x : ComplexSpace d)
    (hf : DifferentiableAt ℝ (complexIndependentJet rest f) x)
    (hg : DifferentiableAt ℝ (complexIndependentJet rest g) x)
    (hfg : ∀ y, complexIndependentJet rest (fun z => f z * g z) y
      = complexIndependentJet rest f y * complexIndependentJet rest g y) :
    ‖complexIndependentJet (slot :: rest) (fun z => f z * g z) x‖
      ≤ ‖complexIndependentJet (slot :: rest) f x‖ * ‖complexIndependentJet rest g x‖
        + ‖complexIndependentJet rest f x‖ * ‖complexIndependentJet (slot :: rest) g x‖ := by
  rw [complexIndependentJet_mul_cons slot rest f g x hf hg hfg]
  calc ‖complexIndependentJet (slot :: rest) f x * complexIndependentJet rest g x
        + complexIndependentJet rest f x * complexIndependentJet (slot :: rest) g x‖
      ≤ ‖complexIndependentJet (slot :: rest) f x * complexIndependentJet rest g x‖
        + ‖complexIndependentJet rest f x * complexIndependentJet (slot :: rest) g x‖ :=
        norm_add_le _ _
    _ ≤ ‖complexIndependentJet (slot :: rest) f x‖ * ‖complexIndependentJet rest g x‖
        + ‖complexIndependentJet rest f x‖ * ‖complexIndependentJet (slot :: rest) g x‖ :=
        add_le_add
          (norm_mul_le (complexIndependentJet (slot :: rest) f x)
            (complexIndependentJet rest g x))
          (norm_mul_le (complexIndependentJet rest f x)
            (complexIndependentJet (slot :: rest) g x))

/-- `EventuallyEq` form of the single-step add rule (for domain-localized
induction: only germ agreement near `x` is needed). -/
theorem complexIndependentJet_add_cons_eventually {d : ℕ}
    (slot : ComplexDerivativeSlot d)
    (rest : List (ComplexDerivativeSlot d)) (f g : ComplexSpace d → ℂ)
    (x : ComplexSpace d)
    (hfg : complexIndependentJet rest (fun z => f z + g z) =ᶠ[𝓝 x]
      fun y => complexIndependentJet rest f y + complexIndependentJet rest g y)
    (hf : DifferentiableAt ℝ (complexIndependentJet rest f) x)
    (hg : DifferentiableAt ℝ (complexIndependentJet rest g) x) :
    complexIndependentJet (slot :: rest) (fun z => f z + g z) x
      = complexIndependentJet (slot :: rest) f x
        + complexIndependentJet (slot :: rest) g x := by
  show fderiv ℝ (complexIndependentJet rest (fun z => f z + g z)) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1))
    = fderiv ℝ (complexIndependentJet rest f) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1))
    + fderiv ℝ (complexIndependentJet rest g) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1))
  rw [hfg.fderiv_eq, fderiv_fun_add hf hg, add_apply]

/-- `EventuallyEq` form of the single-step Leibniz rule. -/
theorem complexIndependentJet_mul_cons_eventually {d : ℕ}
    (slot : ComplexDerivativeSlot d)
    (rest : List (ComplexDerivativeSlot d)) (f g : ComplexSpace d → ℂ)
    (x : ComplexSpace d)
    (hfg : complexIndependentJet rest (fun z => f z * g z) =ᶠ[𝓝 x]
      fun y => complexIndependentJet rest f y * complexIndependentJet rest g y)
    (hf : DifferentiableAt ℝ (complexIndependentJet rest f) x)
    (hg : DifferentiableAt ℝ (complexIndependentJet rest g) x) :
    complexIndependentJet (slot :: rest) (fun z => f z * g z) x
      = complexIndependentJet (slot :: rest) f x * complexIndependentJet rest g x
        + complexIndependentJet rest f x * complexIndependentJet (slot :: rest) g x := by
  show fderiv ℝ (complexIndependentJet rest (fun z => f z * g z)) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1))
    = fderiv ℝ (complexIndependentJet rest f) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1))
      * complexIndependentJet rest g x
    + complexIndependentJet rest f x * fderiv ℝ (complexIndependentJet rest g) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1))
  rw [hfg.fderiv_eq, fderiv_fun_mul hf hg]
  show (complexIndependentJet rest f x • fderiv ℝ (complexIndependentJet rest g) x
    + complexIndependentJet rest g x • fderiv ℝ (complexIndependentJet rest f) x)
    (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
  rw [add_apply]
  show complexIndependentJet rest f x
      • fderiv ℝ (complexIndependentJet rest g) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1))
    + complexIndependentJet rest g x
      • fderiv ℝ (complexIndependentJet rest f) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
  rw [smul_eq_mul, smul_eq_mul]
  ring

/-- Jets of a sum split at every point of an open domain, for every word. -/
theorem complexIndependentJet_add_all {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (f g : ComplexSpace d → ℂ) (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hf : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u f) y)
    (hg : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u g) y) :
    ∀ x ∈ D, complexIndependentJet w (fun z => f z + g z) x
      = complexIndependentJet w f x + complexIndependentJet w g x := by
  induction w with
  | nil => intro x _; rfl
  | cons slot rest ih =>
    intro x hx
    exact complexIndependentJet_add_cons_eventually slot rest f g x
      (by filter_upwards [hD.mem_nhds hx] with y hy using ih y hy)
      (hf rest x hx) (hg rest x hx)

/-- A finite list-sum of functions is differentiable when each member is. -/
theorem differentiableAt_list_sum {d : ℕ} (L : List (ComplexSpace d → ℂ))
    (x : ComplexSpace d) (h : ∀ F ∈ L, DifferentiableAt ℝ F x) :
    DifferentiableAt ℝ (fun y => (L.map fun F => F y).sum) x := by
  induction L with
  | nil => simp
  | cons F L ih =>
    have hF : DifferentiableAt ℝ F x := h F List.mem_cons_self
    have hL : DifferentiableAt ℝ (fun y => (L.map fun G => G y).sum) x :=
      ih (fun G hG => h G (List.mem_cons_of_mem F hG))
    have hfun : (fun y => (((F :: L).map fun G => G y).sum))
        = (fun y => F y + (L.map fun G => G y).sum) := by
      funext y; simp [List.sum_cons]
    rw [hfun]
    exact hF.add hL

/-- A finite indexed list-sum of functions is differentiable when each
member is (single-map form, avoiding function-composition matching). -/
theorem differentiableAt_list_sum_indexed {d : ℕ} {α : Type*}
    (L : List α) (G : α → ComplexSpace d → ℂ)
    (x : ComplexSpace d) (h : ∀ a ∈ L, DifferentiableAt ℝ (G a) x) :
    DifferentiableAt ℝ (fun y => (L.map fun a => G a y).sum) x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : DifferentiableAt ℝ (G a) x := h a List.mem_cons_self
    have hL : DifferentiableAt ℝ (fun y => (L.map fun b => G b y).sum) x :=
      ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    have hfun : (fun y => (((a :: L).map fun b => G b y).sum))
        = (fun y => G a y + (L.map fun b => G b y).sum) := by
      funext y; simp [List.sum_cons]
    rw [hfun]
    exact ha.add hL

/-- `fderiv` distributes over a finite list-sum. -/
theorem fderiv_list_sum {d : ℕ} (L : List (ComplexSpace d → ℂ))
    (x : ComplexSpace d) (v : ComplexSpace d)
    (h : ∀ F ∈ L, DifferentiableAt ℝ F x) :
    fderiv ℝ (fun y => (L.map fun F => F y).sum) x v
      = (L.map fun F => fderiv ℝ F x v).sum := by
  induction L with
  | nil => simp
  | cons F L ih =>
    have hF : DifferentiableAt ℝ F x := h F List.mem_cons_self
    have hLmem : ∀ G ∈ L, DifferentiableAt ℝ G x :=
      fun G hG => h G (List.mem_cons_of_mem F hG)
    have hL := differentiableAt_list_sum L x hLmem
    have hfun : (fun y => (((F :: L).map fun G => G y).sum))
        = (fun y => F y + (L.map fun G => G y).sum) := by
      funext y; simp [List.sum_cons]
    have hsum : ((((F :: L).map fun G => fderiv ℝ G x v).sum))
        = fderiv ℝ F x v + ((L.map fun G => fderiv ℝ G x v).sum) := by
      simp [List.sum_cons]
    rw [hfun, fderiv_fun_add hF hL, hsum]
    exact congrArg₂ (· + ·) rfl (ih hLmem)

/-- `fderiv` distributes over a single-mapped finite list-sum. -/
theorem fderiv_list_sum_indexed {d : ℕ} {α : Type*} (L : List α)
    (G : α → ComplexSpace d → ℂ) (x : ComplexSpace d) (v : ComplexSpace d)
    (h : ∀ a ∈ L, DifferentiableAt ℝ (fun y => G a y) x) :
    fderiv ℝ (fun y => (L.map fun a => G a y).sum) x v =
      ((L.map fun a => fderiv ℝ (fun y => G a y) x v).sum) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : DifferentiableAt ℝ (fun y => G a y) x := h a List.mem_cons_self
    have hLmem : ∀ b ∈ L, DifferentiableAt ℝ (fun y => G b y) x :=
      fun b hb => h b (List.mem_cons_of_mem a hb)
    have hL := differentiableAt_list_sum_indexed L G x hLmem
    have hfun : (fun y => (((a :: L).map fun b => G b y).sum))
        = (fun y => G a y + (L.map fun b => G b y).sum) := by
      funext y; simp [List.sum_cons]
    have hsum : ((((a :: L).map fun b => fderiv ℝ (fun y => G b y) x v).sum))
        = fderiv ℝ (fun y => G a y) x v + ((L.map fun b => fderiv ℝ (fun y => G b y) x v).sum) := by
      simp [List.sum_cons]
    rw [hfun, fderiv_fun_add ha hL, hsum]
    exact congrArg₂ (· + ·) rfl (ih hLmem)


/-- Pointwise Leibniz rule for `fderiv` of an explicit product pair. -/
theorem fderiv_mul_pair {d : ℕ} (A B : ComplexSpace d → ℂ)
    (x v : ComplexSpace d)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    fderiv ℝ (fun y => A y * B y) x v
      = fderiv ℝ A x v * B x + A x * fderiv ℝ B x v := by
  rw [fderiv_fun_mul hA hB, add_apply]
  show A x • fderiv ℝ B x v + B x • fderiv ℝ A x v = _
  rw [smul_eq_mul, smul_eq_mul]
  ring

/-- Explicit subword-split list for the Leibniz rule: every pair distributes
the word's slots between the two factors. The term list depends only on the
word, giving uniform (family-independent) term counts. -/
def wordSplits {d : ℕ} : List (ComplexDerivativeSlot d)
    → List (List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d))
  | [] => [([], [])]
  | slot :: rest => (wordSplits rest).map (fun p => (slot :: p.1, p.2))
      ++ (wordSplits rest).map (fun p => (p.1, slot :: p.2))

/-- Split pairs preserve total word length. -/
theorem wordSplits_length {d : ℕ} (w : List (ComplexDerivativeSlot d)) :
    ∀ p ∈ wordSplits w, p.1.length + p.2.length = w.length := by
  induction w with
  | nil =>
    intro p hp
    simp only [wordSplits, List.mem_singleton] at hp
    subst hp
    simp
  | cons slot rest ih =>
    intro p hp
    simp only [wordSplits, List.mem_append, List.mem_map] at hp
    obtain (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) := hp
    · have hq := ih q hq
      simp only [List.length_cons] at hq ⊢
      omega
    · have hq := ih q hq
      simp only [List.length_cons] at hq ⊢
      omega

/-- Full Leibniz rule with the canonical `wordSplits` term list: the jet of a
product is a finite sum over subword splits depending only on the word
(controlled-family uniformity: the count is independent of the test family). -/
theorem complexIndependentJet_mul_all_explicit {d : ℕ}
    (w : List (ComplexDerivativeSlot d))
    (f g : ComplexSpace d → ℂ) (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hf : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u f) y)
    (hg : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u g) y) :
    ∀ x ∈ D, complexIndependentJet w (fun z => f z * g z) x
      = ((wordSplits w).map fun p =>
        complexIndependentJet p.1 f x * complexIndependentJet p.2 g x).sum := by
  induction w with
  | nil =>
    intro x _
    simp only [wordSplits, complexIndependentJet, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
  | cons slot rest ih =>
    intro x hx
    simp only [wordSplits]
    have hnear : complexIndependentJet rest (fun z => f z * g z) =ᶠ[𝓝 x]
        fun y => ((wordSplits rest).map fun p =>
          complexIndependentJet p.1 f y * complexIndependentJet p.2 g y).sum := by
      filter_upwards [hD.mem_nhds hx] with y hy using ih y hy
    have hdiffSum : ∀ (L : List (List (ComplexDerivativeSlot d)
          × List (ComplexDerivativeSlot d))),
        DifferentiableAt ℝ
          (fun y => (L.map fun p =>
            complexIndependentJet p.1 f y * complexIndependentJet p.2 g y).sum) x := by
      intro L
      induction L with
      | nil => simp
      | cons p L ihL =>
        have hsplit : (fun y => (((p :: L).map fun q =>
            complexIndependentJet q.1 f y * complexIndependentJet q.2 g y).sum))
            = (fun y => (complexIndependentJet p.1 f y * complexIndependentJet p.2 g y)
              + (L.map fun q =>
                complexIndependentJet q.1 f y * complexIndependentJet q.2 g y).sum) := by
          funext y
          simp [List.map_cons, List.sum_cons]
        have hT : DifferentiableAt ℝ
            (fun y => complexIndependentJet p.1 f y * complexIndependentJet p.2 g y) x :=
          ((hf p.1 x hx).mul (hg p.2 x hx))
        rw [hsplit]
        exact hT.add ihL
    have key2 : ∀ (L : List (List (ComplexDerivativeSlot d)
          × List (ComplexDerivativeSlot d))),
        fderiv ℝ (fun y => (L.map fun p =>
          complexIndependentJet p.1 f y * complexIndependentJet p.2 g y).sum) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1))
        = (L.map fun p =>
          complexIndependentJet (slot :: p.1) f x * complexIndependentJet p.2 g x
          + complexIndependentJet p.1 f x * complexIndependentJet (slot :: p.2) g x).sum := by
      intro L
      induction L with
      | nil => simp
      | cons p L ihL =>
        have hp : fderiv ℝ
            (fun y => complexIndependentJet p.1 f y * complexIndependentJet p.2 g y) x
            (Pi.single slot.1 (if slot.2 then Complex.I else 1))
            = complexIndependentJet (slot :: p.1) f x * complexIndependentJet p.2 g x
            + complexIndependentJet p.1 f x * complexIndependentJet (slot :: p.2) g x :=
          fderiv_mul_pair _ _ _ _ (hf p.1 x hx) (hg p.2 x hx)
        have hsplit : (fun y => (((p :: L).map fun q =>
            complexIndependentJet q.1 f y * complexIndependentJet q.2 g y).sum))
            = (fun y => (complexIndependentJet p.1 f y * complexIndependentJet p.2 g y)
              + (L.map fun q =>
                complexIndependentJet q.1 f y * complexIndependentJet q.2 g y).sum) := by
          funext y
          simp [List.map_cons, List.sum_cons]
        have hT : DifferentiableAt ℝ
            (fun y => complexIndependentJet p.1 f y * complexIndependentJet p.2 g y) x :=
          ((hf p.1 x hx).mul (hg p.2 x hx))
        rw [hsplit, fderiv_fun_add hT (hdiffSum L), add_apply,
          hp, ihL, List.map_cons, List.sum_cons]
    have hsplit_sum : ∀ (L : List (List (ComplexDerivativeSlot d)
          × List (ComplexDerivativeSlot d))),
        (L.map fun p =>
          complexIndependentJet (slot :: p.1) f x * complexIndependentJet p.2 g x
          + complexIndependentJet p.1 f x * complexIndependentJet (slot :: p.2) g x).sum
        = (L.map fun p => complexIndependentJet (slot :: p.1) f x
            * complexIndependentJet p.2 g x).sum
        + (L.map fun p => complexIndependentJet p.1 f x
            * complexIndependentJet (slot :: p.2) g x).sum := by
      intro L
      induction L with
      | nil => simp
      | cons p L ihL =>
        simp only [List.map_cons, List.sum_cons, ihL]
        ac_rfl
    have hcollapseF : ∀ (L : List (List (ComplexDerivativeSlot d)
          × List (ComplexDerivativeSlot d))),
        ((((L.map fun p => (slot :: p.1, p.2)).map fun p =>
          complexIndependentJet p.1 f x * complexIndependentJet p.2 g x).sum))
        = ((L.map fun p => complexIndependentJet (slot :: p.1) f x
          * complexIndependentJet p.2 g x).sum) := by
      intro L
      induction L with
      | nil => simp
      | cons p L ihL =>
        simp only [List.map_cons, List.sum_cons, ihL]
    have hcollapseG : ∀ (L : List (List (ComplexDerivativeSlot d)
          × List (ComplexDerivativeSlot d))),
        ((((L.map fun p => (p.1, slot :: p.2)).map fun p =>
          complexIndependentJet p.1 f x * complexIndependentJet p.2 g x).sum))
        = ((L.map fun p => complexIndependentJet p.1 f x
          * complexIndependentJet (slot :: p.2) g x).sum) := by
      intro L
      induction L with
      | nil => simp
      | cons p L ihL =>
        simp only [List.map_cons, List.sum_cons, ihL]
    have hbridge : ∀ (L : List (List (ComplexDerivativeSlot d)
          × List (ComplexDerivativeSlot d))),
        ((((L.map fun p => (slot :: p.1, p.2))
          ++ (L.map fun p => (p.1, slot :: p.2))).map fun p =>
          complexIndependentJet p.1 f x * complexIndependentJet p.2 g x).sum)
        = (L.map fun p =>
          complexIndependentJet (slot :: p.1) f x * complexIndependentJet p.2 g x
          + complexIndependentJet p.1 f x * complexIndependentJet (slot :: p.2) g x).sum := by
      intro L
      rw [List.map_append, List.sum_append, hcollapseF L, hcollapseG L]
      exact (hsplit_sum L).symm
    show fderiv ℝ (complexIndependentJet rest (fun z => f z * g z)) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
    rw [hnear.fderiv_eq, key2 (wordSplits rest), hbridge (wordSplits rest)]

/-- Existential form of the full Leibniz rule (forwards to the explicit list). -/
theorem complexIndependentJet_mul_all {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (f g : ComplexSpace d → ℂ) (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hf : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u f) y)
    (hg : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u g) y) :
    ∃ L : List (List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d)),
    ∀ x ∈ D, complexIndependentJet w (fun z => f z * g z) x
      = (L.map fun p =>
        complexIndependentJet p.1 f x * complexIndependentJet p.2 g x).sum := by
  exact ⟨wordSplits w,
    complexIndependentJet_mul_all_explicit w f g D hD hf hg⟩

/-- Norm of a list sum is bounded by the sum of norms, in mapped form
(stated to avoid function-composition matching). -/
theorem norm_list_sum_le_map {α : Type*} (L : List α) (F : α → ℂ) :
    ‖(L.map F).sum‖ ≤ (L.map fun p => ‖F p‖).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact le_trans (norm_add_le _ _) (add_le_add (le_refl _) ih)

/-- Norm form of jet-add splitting (for growth transfer). -/
theorem complexIndependentJet_add_all_norm {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (f g : ComplexSpace d → ℂ) (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hf : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u f) y)
    (hg : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u g) y) :
    ∀ x ∈ D, ‖complexIndependentJet w (fun z => f z + g z) x‖
      ≤ ‖complexIndependentJet w f x‖ + ‖complexIndependentJet w g x‖ := by
  intro x hx
  rw [complexIndependentJet_add_all w f g D hD hf hg x hx]
  exact norm_add_le _ _

/-- Norm form of the full Leibniz rule over the explicit `wordSplits` list:
output-jet norm is bounded by a finite uniform sum of input-jet-norm
products. -/
theorem complexIndependentJet_mul_all_norm {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (f g : ComplexSpace d → ℂ) (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hf : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u f) y)
    (hg : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u g) y) :
    ∀ x ∈ D, ‖complexIndependentJet w (fun z => f z * g z) x‖
      ≤ ((wordSplits w).map fun p =>
        ‖complexIndependentJet p.1 f x‖ * ‖complexIndependentJet p.2 g x‖).sum := by
  intro x hx
  calc ‖complexIndependentJet w (fun z => f z * g z) x‖
      = ‖(((wordSplits w).map fun p =>
        complexIndependentJet p.1 f x * complexIndependentJet p.2 g x).sum)‖ := by
        rw [complexIndependentJet_mul_all_explicit w f g D hD hf hg x hx]
    _ ≤ ((wordSplits w).map fun p =>
        ‖complexIndependentJet p.1 f x * complexIndependentJet p.2 g x‖).sum :=
        norm_list_sum_le_map _ _
    _ = ((wordSplits w).map fun p =>
        ‖complexIndependentJet p.1 f x‖ * ‖complexIndependentJet p.2 g x‖).sum := by
        simp only [norm_mul]

/-- Jets of a constant function vanish at every positive-length word. -/
theorem complexIndependentJet_const {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (z : ℂ) (x : ComplexSpace d) :
    w ≠ [] → complexIndependentJet w (fun _ => z) x = 0 := by
  revert x
  induction w with
  | nil => intro x hw; exact absurd rfl hw
  | cons slot rest ih =>
    intro x _
    by_cases hrr : rest = []
    · rw [hrr]
      show fderiv ℝ (Function.const _ z) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = 0
      rw [fderiv_const]
      simp
    · have hfun : complexIndependentJet rest (fun _ => z) = fun _ => (0 : ℂ) :=
        funext fun y => ih y hrr
      show fderiv ℝ (complexIndependentJet rest (fun _ => z)) x _ = 0
      rw [hfun]
      simp

/-- All jet words of length at most `K`, as a finset (finite since slots are). -/
def jetWords (d K : ℕ) : Finset (List (ComplexDerivativeSlot d)) :=
  (Finset.range (K + 1)).biUnion fun n =>
    Finset.univ.image fun f : Fin n → ComplexDerivativeSlot d => List.ofFn f

/-- Membership in `jetWords` is exactly the length bound. -/
theorem mem_jetWords {d K : ℕ} {w : List (ComplexDerivativeSlot d)} :
    w ∈ jetWords d K ↔ w.length ≤ K := by
  constructor
  · intro hw
    simp only [jetWords, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image, Finset.mem_univ, true_and] at hw
    obtain ⟨n, hn, f, rfl⟩ := hw
    rw [List.length_ofFn]
    omega
  · intro hw
    simp only [jetWords, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨w.length, by omega, (fun i : Fin w.length => w[i.val]), by simp⟩

/-- Jets of a polynomial evaluation are differentiable whenever all input
jets are (provides every side condition the transfer needs). -/
theorem polyJet_differentiable {d : ℕ} (p : PacketPolynomial s)
    (F : Fin s → ComplexSpace d → ℂ)
    (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hF : ∀ i u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u (F i)) y) :
    ∀ u y, y ∈ D → DifferentiableAt ℝ
      (complexIndependentJet u (fun z => p.eval fun i => F i z)) y := by
  induction p with
  | constant z =>
    intro u y hy
    have hE : (fun z_1 => (PacketPolynomial.constant z).eval fun i => F i z_1)
        = fun _ => z := rfl
    rw [hE]
    by_cases hu : u = []
    · subst hu
      exact differentiableAt_const _
    · have hfun : complexIndependentJet u (fun _ => z) = fun _ => (0 : ℂ) :=
        funext fun y_1 => complexIndependentJet_const u z y_1 hu
      rw [hfun]
      exact differentiableAt_const _
  | input i =>
    intro u y hy
    have hE : (fun z => (PacketPolynomial.input i).eval fun j => F j z) = F i :=
      rfl
    rw [hE]
    exact hF i u y hy
  | add f g ihf ihg =>
    intro u y hy
    have hE : (fun z => (PacketPolynomial.add f g).eval fun i => F i z)
        = (fun z => (fun w => f.eval fun i => F i w) z
          + (fun w => g.eval fun i => F i w) z) := rfl
    rw [hE]
    have hdiff : DifferentiableAt ℝ (fun z =>
        complexIndependentJet u (fun w => f.eval fun i => F i w) z
        + complexIndependentJet u (fun w => g.eval fun i => F i w) z) y :=
      (ihf u y hy).add (ihg u y hy)
    have hnear : complexIndependentJet u
          (fun z => (fun w => f.eval fun i => F i w) z
            + (fun w => g.eval fun i => F i w) z) =ᶠ[𝓝 y] fun z =>
          complexIndependentJet u (fun w => f.eval fun i => F i w) z
          + complexIndependentJet u (fun w => g.eval fun i => F i w) z := by
      filter_upwards [hD.mem_nhds hy] with z hz
      exact complexIndependentJet_add_all u _ _ D hD
        (fun u y hy => ihf u y hy) (fun u y hy => ihg u y hy) z hz
    exact hdiff.congr_of_eventuallyEq hnear
  | mul f g ihf ihg =>
    intro u y hy
    have hE : (fun z => (PacketPolynomial.mul f g).eval fun i => F i z)
        = (fun z => (fun w => f.eval fun i => F i w) z
          * (fun w => g.eval fun i => F i w) z) := rfl
    rw [hE]
    have hnear : complexIndependentJet u
          (fun z => (fun w => f.eval fun i => F i w) z
            * (fun w => g.eval fun i => F i w) z) =ᶠ[𝓝 y] fun z =>
          (((wordSplits u).map fun p =>
            complexIndependentJet p.1 (fun w => f.eval fun i => F i w) z
            * complexIndependentJet p.2 (fun w => g.eval fun i => F i w) z).sum) := by
      filter_upwards [hD.mem_nhds hy] with z hz
      exact complexIndependentJet_mul_all_explicit u _ _ D hD
        (fun u y hy => ihf u y hy) (fun u y hy => ihg u y hy) z hz
    have hdiff : ∀ (L : List (List (ComplexDerivativeSlot d)
          × List (ComplexDerivativeSlot d))), DifferentiableAt ℝ (fun z =>
        (L.map fun p =>
          complexIndependentJet p.1 (fun w => f.eval fun i => F i w) z
          * complexIndependentJet p.2 (fun w => g.eval fun i => F i w) z).sum) y := by
      intro L
      induction L with
      | nil => simp
      | cons p L ihL =>
        have hsplit : (fun z => (((p :: L).map fun q =>
            complexIndependentJet q.1 (fun w => f.eval fun i => F i w) z
            * complexIndependentJet q.2 (fun w => g.eval fun i => F i w) z).sum))
            = (fun z => (complexIndependentJet p.1 (fun w => f.eval fun i => F i w) z
              * complexIndependentJet p.2 (fun w => g.eval fun i => F i w) z)
              + (L.map fun q =>
                complexIndependentJet q.1 (fun w => f.eval fun i => F i w) z
                * complexIndependentJet q.2 (fun w => g.eval fun i => F i w) z).sum) := by
          funext z
          simp [List.map_cons, List.sum_cons]
        have hT : DifferentiableAt ℝ (fun z =>
            complexIndependentJet p.1 (fun w => f.eval fun i => F i w) z
            * complexIndependentJet p.2 (fun w => g.eval fun i => F i w) z) y :=
          ((ihf p.1 y hy).mul (ihg p.2 y hy))
        rw [hsplit]
        exact hT.add ihL
    exact (hdiff (wordSplits u)).congr_of_eventuallyEq hnear

/-- Explicit jet-growth constant (note the `2 ^ K` product-depth factor for
the uniform Leibniz term count). -/
def polyJetBoundC (K : ℕ) : PacketPolynomial s → ℝ
  | .constant z => max 1 ‖z‖
  | .input _ => 1
  | .add f g => polyJetBoundC K f + polyJetBoundC K g
  | .mul f g => (2 : ℝ) ^ K * (polyJetBoundC K f * polyJetBoundC K g)

/-- The jet-growth constant is at least one. -/
theorem polyJetBoundC_ge_one (K : ℕ) (p : PacketPolynomial s) :
    1 ≤ polyJetBoundC K p := by
  induction p with
  | constant z => simp only [polyJetBoundC]; exact le_max_left 1 ‖z‖
  | input _ => simp only [polyJetBoundC]; exact le_refl 1
  | add f g ihf ihg =>
    simp only [polyJetBoundC]
    have h1 : (0 : ℝ) ≤ polyJetBoundC K g := by linarith [ihg]
    linarith [ihf, h1]
  | mul f g ihf ihg =>
    simp only [polyJetBoundC]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ K := pow_nonneg (by norm_num) _
    have hCfCg : (1 : ℝ) ≤ polyJetBoundC K f * polyJetBoundC K g := by
      have h := mul_le_mul ihf ihg (by norm_num) (by linarith)
      simpa using h
    have hfin := mul_le_mul h2 hCfCg (by norm_num) h2nn
    simpa using hfin

/-- Input-jet majorant over all words of length at most `K`. -/
def jetMajorant {d : ℕ} (F : Fin s → ComplexSpace d → ℂ) (x : ComplexSpace d)
    (K : ℕ) : ℝ :=
  ∑ q ∈ Finset.univ.product (jetWords d K),
    ‖complexIndependentJet q.2 (F q.1) x‖

/-- The majorant is nonnegative. -/
theorem jetMajorant_nonneg {d : ℕ} (F : Fin s → ComplexSpace d → ℂ)
    (x : ComplexSpace d) (K : ℕ) : 0 ≤ jetMajorant F x K :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- The Leibniz split list has exactly `2 ^ |w|` terms. -/
theorem wordSplits_card {d : ℕ} (w : List (ComplexDerivativeSlot d)) :
    (wordSplits w).length = 2 ^ w.length := by
  induction w with
  | nil => simp [wordSplits]
  | cons slot rest ih =>
    simp only [wordSplits, List.length_map, List.length_append, List.length_cons,
      ih, pow_succ]
    ring

/-- A list sum is bounded by length times a uniform bound. -/
theorem list_sum_le_length_mul (L : List ℝ) (B : ℝ) (h : ∀ b ∈ L, b ≤ B) :
    L.sum ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : a ≤ B := h a List.mem_cons_self
    have hrest := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    simp only [List.sum_cons, List.length_cons] at hrest ⊢
    have hcast : ((L.length + 1 : ℕ) : ℝ) = (L.length : ℝ) + 1 := by
      push_cast
      ring
    rw [hcast, add_mul, one_mul]
    linarith [ha, hrest]

/-- Polynomial jet majorant bound: output jets are controlled by an explicit
constant times a power of one plus the input-jet majorant. This is the
estimate behind finite suitability of the sum/product rules. -/
theorem polyJet_norm_bound {d : ℕ} (p : PacketPolynomial s)
    (F : Fin s → ComplexSpace d → ℂ)
    (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hF : ∀ i u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u (F i)) y)
    (K : ℕ) :
    ∀ (w : List (ComplexDerivativeSlot d)), w.length ≤ K → ∀ x ∈ D,
    ‖complexIndependentJet w (fun y => p.eval fun i => F i y) x‖
      ≤ polyJetBoundC K p * (1 + jetMajorant F x K) ^ polyBoundD p := by
  have hmem : ∀ (x : ComplexSpace d) (i : Fin s) (u : List (ComplexDerivativeSlot d)),
      u.length ≤ K →
      ‖complexIndependentJet u (F i) x‖ ≤ jetMajorant F x K := by
    intro x i u hu
    have hmem' : (i, u) ∈ Finset.univ.product (jetWords d K) :=
      Finset.mem_product.mpr ⟨Finset.mem_univ i, mem_jetWords.mpr hu⟩
    have hsing : ‖complexIndependentJet u (F i) x‖
        = ∑ q ∈ ({(i, u)} : Finset (Fin s × List (ComplexDerivativeSlot d))),
          ‖complexIndependentJet q.2 (F q.1) x‖ :=
      (Finset.sum_singleton
        (fun q : Fin s × List (ComplexDerivativeSlot d) =>
          ‖complexIndependentJet q.2 (F q.1) x‖) (i, u)).symm
    rw [hsing]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.singleton_subset_iff.mpr hmem') (fun q _ _ => norm_nonneg _)
  have hJnn : ∀ x, (0 : ℝ) ≤ jetMajorant F x K :=
    fun x => jetMajorant_nonneg F x K
  have hbase : ∀ x, (1 : ℝ) ≤ 1 + jetMajorant F x K := by
    intro x
    have hJ := jetMajorant_nonneg F x K
    linarith
  induction p with
  | constant z =>
    intro w hw x hx
    by_cases hnil : w = []
    · subst hnil
      simp only [PacketPolynomial.eval, complexIndependentJet, polyJetBoundC,
        polyBoundD, pow_zero, mul_one]
      exact le_max_right 1 ‖z‖
    · have hJ : (0 : ℝ) ≤ jetMajorant F x K := hJnn x
      have h0 : complexIndependentJet w
          (fun y => (PacketPolynomial.constant z).eval fun i => F i y) x = 0 := by
        have hE : (fun y => (PacketPolynomial.constant z).eval fun i => F i y)
            = fun _ => z := rfl
        rw [hE]
        exact complexIndependentJet_const w z x hnil
      rw [h0]
      simp only [norm_zero]
      have hC : (0 : ℝ) ≤ polyJetBoundC K (PacketPolynomial.constant z : PacketPolynomial s) := by
        have h1 := polyJetBoundC_ge_one K (PacketPolynomial.constant z : PacketPolynomial s)
        linarith
      have hMnn : (0 : ℝ) ≤ 1 + jetMajorant F x K := by linarith [hJ]
      exact mul_nonneg hC
        (pow_nonneg hMnn (polyBoundD (PacketPolynomial.constant z : PacketPolynomial s)))
  | input i =>
    intro w hw x hx
    have hE : (fun y => (PacketPolynomial.input i).eval fun j => F j y) = F i :=
      rfl
    rw [hE]
    simp only [polyJetBoundC, polyBoundD, pow_one]
    have hle := hmem x i w hw
    have hJ := hJnn x
    linarith [hle, hJ]
  | add f g ihf ihg =>
    intro w hw x hx
    calc ‖complexIndependentJet w
          (fun y => (PacketPolynomial.add f g).eval fun i => F i y) x‖
        ≤ ‖complexIndependentJet w (fun z => f.eval fun i => F i z) x‖
          + ‖complexIndependentJet w (fun z => g.eval fun i => F i z) x‖ :=
          complexIndependentJet_add_all_norm w
            (fun z => f.eval fun i => F i z) (fun z => g.eval fun i => F i z)
            D hD
            (fun u y hy => polyJet_differentiable f F D hD hF u y hy)
            (fun u y hy => polyJet_differentiable g F D hD hF u y hy) x hx
      _ ≤ polyJetBoundC K f * (1 + jetMajorant F x K) ^ polyBoundD f
          + polyJetBoundC K g * (1 + jetMajorant F x K) ^ polyBoundD g :=
          add_le_add (ihf w hw x hx) (ihg w hw x hx)
      _ ≤ (polyJetBoundC K f + polyJetBoundC K g)
          * (1 + jetMajorant F x K)
            ^ max (polyBoundD f) (polyBoundD g) := by
          have hCf : (0 : ℝ) ≤ polyJetBoundC K f := by
            have h1 := polyJetBoundC_ge_one K f; linarith
          have hCg : (0 : ℝ) ≤ polyJetBoundC K g := by
            have h1 := polyJetBoundC_ge_one K g; linarith
          have hf : (1 + jetMajorant F x K) ^ polyBoundD f ≤
              (1 + jetMajorant F x K)
                ^ max (polyBoundD f) (polyBoundD g) :=
            pow_le_pow_right₀ (hbase x) (Nat.le_max_left _ _)
          have hg : (1 + jetMajorant F x K) ^ polyBoundD g ≤
              (1 + jetMajorant F x K)
                ^ max (polyBoundD f) (polyBoundD g) :=
            pow_le_pow_right₀ (hbase x) (Nat.le_max_right _ _)
          calc polyJetBoundC K f * (1 + jetMajorant F x K) ^ polyBoundD f
              + polyJetBoundC K g * (1 + jetMajorant F x K) ^ polyBoundD g
            ≤ polyJetBoundC K f * (1 + jetMajorant F x K)
                ^ max (polyBoundD f) (polyBoundD g)
              + polyJetBoundC K g * (1 + jetMajorant F x K)
                ^ max (polyBoundD f) (polyBoundD g) :=
              add_le_add (mul_le_mul_of_nonneg_left hf hCf)
                (mul_le_mul_of_nonneg_left hg hCg)
            _ = (polyJetBoundC K f + polyJetBoundC K g)
                * (1 + jetMajorant F x K)
                  ^ max (polyBoundD f) (polyBoundD g) := by ring
      _ = polyJetBoundC K (PacketPolynomial.add f g)
          * (1 + jetMajorant F x K)
            ^ polyBoundD (PacketPolynomial.add f g) := by
          simp only [polyJetBoundC, polyBoundD]
  | mul f g ihf ihg =>
    intro w hw x hx
    have hJ : (0 : ℝ) ≤ jetMajorant F x K := hJnn x
    have hleib := complexIndependentJet_mul_all_norm w
      (fun z => f.eval fun i => F i z) (fun z => g.eval fun i => F i z)
      D hD
      (fun u y hy => polyJet_differentiable f F D hD hF u y hy)
      (fun u y hy => polyJet_differentiable g F D hD hF u y hy) x hx
    have hterm : ∀ q ∈ wordSplits w,
        ‖complexIndependentJet q.1 (fun z => f.eval fun i => F i z) x‖
        * ‖complexIndependentJet q.2 (fun z => g.eval fun i => F i z) x‖
        ≤ (polyJetBoundC K f * (1 + jetMajorant F x K) ^ polyBoundD f)
        * (polyJetBoundC K g * (1 + jetMajorant F x K) ^ polyBoundD g) := by
      intro q hq
      have hlen := wordSplits_length w q hq
      have hu : q.1.length ≤ K := by omega
      have hv : q.2.length ≤ K := by omega
      have hCf : (0 : ℝ) ≤ polyJetBoundC K f
          * (1 + jetMajorant F x K) ^ polyBoundD f :=
        mul_nonneg (by have h1 := polyJetBoundC_ge_one K f; linarith)
          (pow_nonneg (by linarith) _)
      exact mul_le_mul (ihf q.1 hu x hx) (ihg q.2 hv x hx)
        (norm_nonneg _) hCf
    have hsum : ((wordSplits w).map fun p =>
        ‖complexIndependentJet p.1 (fun z => f.eval fun i => F i z) x‖
        * ‖complexIndependentJet p.2 (fun z => g.eval fun i => F i z) x‖).sum
        ≤ ((((wordSplits w).map fun p =>
        ‖complexIndependentJet p.1 (fun z => f.eval fun i => F i z) x‖
        * ‖complexIndependentJet p.2 (fun z => g.eval fun i => F i z) x‖).length) : ℝ)
        * ((polyJetBoundC K f
          * (1 + jetMajorant F x K) ^ polyBoundD f)
          * (polyJetBoundC K g * (1 + jetMajorant F x K) ^ polyBoundD g)) :=
      list_sum_le_length_mul
        ((wordSplits w).map fun p =>
          ‖complexIndependentJet p.1 (fun z => f.eval fun i => F i z) x‖
          * ‖complexIndependentJet p.2 (fun z => g.eval fun i => F i z) x‖)
        ((polyJetBoundC K f * (1 + jetMajorant F x K) ^ polyBoundD f)
          * (polyJetBoundC K g * (1 + jetMajorant F x K) ^ polyBoundD g))
        (fun b hb => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
          exact hterm q hq)
    have hcard : ((wordSplits w).length : ℝ) ≤ (2 : ℝ) ^ K := by
      rw [wordSplits_card w]
      have h3 : (2 : ℝ) ^ w.length ≤ (2 : ℝ) ^ K :=
        pow_le_pow_right₀ (by norm_num) hw
      have hcast : (((2 ^ w.length : ℕ)) : ℝ) = (2 : ℝ) ^ w.length := by
        norm_cast
      rw [hcast]
      exact h3
    have hprod : (0 : ℝ) ≤ (polyJetBoundC K f
        * (1 + jetMajorant F x K) ^ polyBoundD f)
        * (polyJetBoundC K g * (1 + jetMajorant F x K) ^ polyBoundD g) :=
      mul_nonneg
        (mul_nonneg (by have h1 := polyJetBoundC_ge_one K f; linarith)
          (pow_nonneg (by linarith) _))
        (mul_nonneg (by have h1 := polyJetBoundC_ge_one K g; linarith)
          (pow_nonneg (by linarith) _))
    calc ‖complexIndependentJet w
          (fun y => (PacketPolynomial.mul f g).eval fun i => F i y) x‖
        ≤ ((wordSplits w).map fun p =>
          ‖complexIndependentJet p.1 (fun z => f.eval fun i => F i z) x‖
          * ‖complexIndependentJet p.2 (fun z => g.eval fun i => F i z) x‖).sum :=
          hleib
      _ ≤ ((((wordSplits w).map fun p =>
        ‖complexIndependentJet p.1 (fun z => f.eval fun i => F i z) x‖
        * ‖complexIndependentJet p.2 (fun z => g.eval fun i => F i z) x‖).length) : ℝ)
        * ((polyJetBoundC K f
          * (1 + jetMajorant F x K) ^ polyBoundD f)
          * (polyJetBoundC K g * (1 + jetMajorant F x K) ^ polyBoundD g)) :=
          hsum
      _ = (wordSplits w).length * ((polyJetBoundC K f
          * (1 + jetMajorant F x K) ^ polyBoundD f)
          * (polyJetBoundC K g * (1 + jetMajorant F x K) ^ polyBoundD g)) := by
          rw [List.length_map]
      _ ≤ (2 : ℝ) ^ K * ((polyJetBoundC K f
          * (1 + jetMajorant F x K) ^ polyBoundD f)
          * (polyJetBoundC K g * (1 + jetMajorant F x K) ^ polyBoundD g)) :=
          mul_le_mul_of_nonneg_right hcard hprod
      _ = polyJetBoundC K (PacketPolynomial.mul f g)
          * (1 + jetMajorant F x K)
            ^ polyBoundD (PacketPolynomial.mul f g) := by
          simp only [polyJetBoundC, polyBoundD, pow_add]
          ring

/-- `logPlusNorm` form of the jet majorant bound. -/
theorem polyJetLogPlusNorm_le {d : ℕ} (p : PacketPolynomial s)
    (F : Fin s → ComplexSpace d → ℂ)
    (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hF : ∀ i u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u (F i)) y)
    (K : ℕ) (w : List (ComplexDerivativeSlot d)) (hw : w.length ≤ K)
    (x : ComplexSpace d) (hx : x ∈ D) :
    logPlusNorm (complexIndependentJet w (fun y => p.eval fun i => F i y) x)
      ≤ Real.log (polyJetBoundC K p) +
        polyBoundD p * Real.log (1 + jetMajorant F x K) := by
  have hC1 : (1 : ℝ) ≤ polyJetBoundC K p := polyJetBoundC_ge_one K p
  have hCpos : (0 : ℝ) < polyJetBoundC K p := by linarith
  have hMnn : (0 : ℝ) ≤ jetMajorant F x K := jetMajorant_nonneg F x K
  have hbase1 : (1 : ℝ) ≤ 1 + jetMajorant F x K := by linarith
  have hpow1 : (1 : ℝ) ≤ (1 + jetMajorant F x K) ^ polyBoundD p :=
    one_le_pow₀ hbase1
  have hRHS1 : (1 : ℝ) ≤ polyJetBoundC K p * (1 + jetMajorant F x K) ^ polyBoundD p := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ polyJetBoundC K p * (1 + jetMajorant F x K) ^ polyBoundD p :=
        mul_le_mul hC1 hpow1 (by norm_num) (by linarith)
  have hmax : max 1 ‖complexIndependentJet w (fun y => p.eval fun i => F i y) x‖
      ≤ polyJetBoundC K p * (1 + jetMajorant F x K) ^ polyBoundD p := by
    apply max_le hRHS1
    exact polyJet_norm_bound p F D hD hF K w hw x hx
  have hmaxpos : (0 : ℝ) < max 1 ‖complexIndependentJet w
      (fun y => p.eval fun i => F i y) x‖ := by
    linarith [le_max_left (1 : ℝ) ‖complexIndependentJet w
      (fun y => p.eval fun i => F i y) x‖]
  have hRHSpos : (0 : ℝ)
      < polyJetBoundC K p * (1 + jetMajorant F x K) ^ polyBoundD p := by
    linarith [hRHS1]
  calc logPlusNorm (complexIndependentJet w (fun y => p.eval fun i => F i y) x)
      = Real.log (max 1 ‖complexIndependentJet w
        (fun y => p.eval fun i => F i y) x‖) := rfl
    _ ≤ Real.log (polyJetBoundC K p * (1 + jetMajorant F x K) ^ polyBoundD p) :=
        Real.log_le_log hmaxpos hmax
    _ = Real.log (polyJetBoundC K p)
        + polyBoundD p * Real.log (1 + jetMajorant F x K) := by
        rw [Real.log_mul (ne_of_gt hCpos)
          (ne_of_gt (pow_pos (by linarith) _)), Real.log_pow]

/-- Decompose `log (1 + majorant)` into an explicit constant plus input
`logPlusNorm` sums over the pair-indexed majorant. -/
theorem polyJetLogSum_le {d : ℕ} (F : Fin s → ComplexSpace d → ℂ)
    (x : ComplexSpace d) (K : ℕ) :
    Real.log (1 + jetMajorant F x K)
      ≤ ((Finset.univ : Finset (Fin s)).product (jetWords d K)).card * Real.log 2
        + ∑ q ∈ Finset.univ.product (jetWords d K),
          logPlusNorm (complexIndependentJet q.2 (F q.1) x) := by
  classical
  set t : Finset (Fin s × List (ComplexDerivativeSlot d)) :=
    Finset.univ.product (jetWords d K) with ht
  have ha : ∀ q : Fin s × List (ComplexDerivativeSlot d),
      (0 : ℝ) ≤ ‖complexIndependentJet q.2 (F q.1) x‖ :=
    fun q => norm_nonneg _
  have h1Mpos : (0 : ℝ) < 1 + jetMajorant F x K := by
    have hsum : (0 : ℝ) ≤ jetMajorant F x K := jetMajorant_nonneg F x K
    linarith
  have hprod : 1 + jetMajorant F x K ≤ ∏ q ∈ t, (1 + ‖complexIndependentJet q.2 (F q.1) x‖) := by
    have hbase := one_add_sum_le_prod t
      (fun q : Fin s × List (ComplexDerivativeSlot d) =>
        ‖complexIndependentJet q.2 (F q.1) x‖) ha
    simp only [jetMajorant] at hbase ⊢
    exact hbase
  have hlogprod : Real.log (1 + jetMajorant F x K)
      ≤ ∑ q ∈ t, Real.log (1 + ‖complexIndependentJet q.2 (F q.1) x‖) := by
    have hpos : ∀ q ∈ t, (0 : ℝ) < 1 + ‖complexIndependentJet q.2 (F q.1) x‖ := by
      intro q _
      have := ha q
      linarith
    have heq : Real.log (∏ q ∈ t, (1 + ‖complexIndependentJet q.2 (F q.1) x‖))
        = ∑ q ∈ t, Real.log (1 + ‖complexIndependentJet q.2 (F q.1) x‖) :=
      Real.log_prod (fun q hq => ne_of_gt (hpos q hq))
    calc Real.log (1 + jetMajorant F x K)
        ≤ Real.log (∏ q ∈ t, (1 + ‖complexIndependentJet q.2 (F q.1) x‖)) :=
          Real.log_le_log h1Mpos hprod
      _ = ∑ q ∈ t, Real.log (1 + ‖complexIndependentJet q.2 (F q.1) x‖) := heq
  have hterm : ∀ q : Fin s × List (ComplexDerivativeSlot d),
      Real.log (1 + ‖complexIndependentJet q.2 (F q.1) x‖)
        ≤ Real.log 2 + logPlusNorm (complexIndependentJet q.2 (F q.1) x) := by
    intro q
    have hPpos : (0 : ℝ) < max 1 ‖complexIndependentJet q.2 (F q.1) x‖ := by
      have := ha q
      linarith [le_max_left (1 : ℝ) ‖complexIndependentJet q.2 (F q.1) x‖]
    have hle : (1 : ℝ) + ‖complexIndependentJet q.2 (F q.1) x‖
        ≤ 2 * max 1 ‖complexIndependentJet q.2 (F q.1) x‖ := by
      have h1 : ‖complexIndependentJet q.2 (F q.1) x‖
          ≤ max 1 ‖complexIndependentJet q.2 (F q.1) x‖ :=
        le_max_right 1 _
      have h2 : (1 : ℝ) ≤ max 1 ‖complexIndependentJet q.2 (F q.1) x‖ :=
        le_max_left 1 _
      linarith
    have h12pos : (0 : ℝ) < 1 + ‖complexIndependentJet q.2 (F q.1) x‖ := by
      have := ha q
      linarith
    calc Real.log (1 + ‖complexIndependentJet q.2 (F q.1) x‖)
        ≤ Real.log (2 * max 1 ‖complexIndependentJet q.2 (F q.1) x‖) :=
          Real.log_le_log h12pos hle
      _ = Real.log 2 + logPlusNorm (complexIndependentJet q.2 (F q.1) x) := by
          rw [Real.log_mul (by norm_num) (ne_of_gt hPpos)]
          rfl
  calc Real.log (1 + jetMajorant F x K) ≤ ∑ q ∈ t, Real.log (1 + ‖complexIndependentJet q.2 (F q.1) x‖) :=
        hlogprod
    _ ≤ ∑ q ∈ t, (Real.log 2
        + logPlusNorm (complexIndependentJet q.2 (F q.1) x)) :=
        Finset.sum_le_sum fun q _ => hterm q
    _ = t.card * Real.log 2
        + ∑ q ∈ t, logPlusNorm (complexIndependentJet q.2 (F q.1) x) := by
        rw [Finset.sum_add_distrib]
        congr 1
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Combined uniform jet bound in input `logPlusNorm`s (for growth transfer). -/
theorem polyJetLogPlusNorm_input_le {d : ℕ} (p : PacketPolynomial s)
    (F : Fin s → ComplexSpace d → ℂ)
    (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hF : ∀ i u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u (F i)) y)
    (K : ℕ) (w : List (ComplexDerivativeSlot d)) (hw : w.length ≤ K)
    (x : ComplexSpace d) (hx : x ∈ D) :
    logPlusNorm (complexIndependentJet w (fun y => p.eval fun i => F i y) x)
      ≤ Real.log (polyJetBoundC K p) +
        polyBoundD p * (((Finset.univ : Finset (Fin s)).product (jetWords d K)).card
          * Real.log 2
          + ∑ q ∈ (Finset.univ : Finset (Fin s)).product (jetWords d K),
            logPlusNorm (complexIndependentJet q.2 (F q.1) x)) := by
  have h1 := polyJetLogPlusNorm_le p F D hD hF K w hw x hx
  have h2 := polyJetLogSum_le F x K
  have hd : (0 : ℝ) ≤ (polyBoundD p : ℝ) := Nat.cast_nonneg _
  have h3 : (polyBoundD p : ℝ) * Real.log (1 + jetMajorant F x K) ≤
      (polyBoundD p : ℝ) * (((Finset.univ : Finset (Fin s)).product
        (jetWords d K)).card * Real.log 2
        + ∑ q ∈ (Finset.univ : Finset (Fin s)).product (jetWords d K),
          logPlusNorm (complexIndependentJet q.2 (F q.1) x)) :=
    mul_le_mul_of_nonneg_left h2 hd
  linarith [h1, h3]

/-- Transfer-shaped jet bound: under uniform input `logPlusNorm` bounds linear
in `S`, the output jet obeys an explicit bound of the same linear shape.
This is the analytic core of `raw_growth` transfer. -/
theorem polyJetLogPlusNorm_transfer {d : ℕ} (p : PacketPolynomial s)
    (F : Fin s → ComplexSpace d → ℂ)
    (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hF : ∀ i u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u (F i)) y)
    (K : ℕ) (w : List (ComplexDerivativeSlot d)) (hw : w.length ≤ K)
    (x : ComplexSpace d) (hx : x ∈ D) (S C₁ C₀ : ℝ)
    (hIn : ∀ (i : Fin s) (u : List (ComplexDerivativeSlot d)), u ∈ jetWords d K →
      logPlusNorm (complexIndependentJet u (F i) x) ≤ C₁ * S + C₀) :
    logPlusNorm (complexIndependentJet w (fun y => p.eval fun i => F i y) x)
      ≤ Real.log (polyJetBoundC K p) + polyBoundD p *
        (((Finset.univ : Finset (Fin s)).product (jetWords d K)).card * Real.log 2
          + ((Finset.univ : Finset (Fin s)).product (jetWords d K)).card
            * (C₁ * S + C₀)) := by
  have h1 := polyJetLogPlusNorm_input_le p F D hD hF K w hw x hx
  have hsum : ∑ q ∈ (Finset.univ : Finset (Fin s)).product (jetWords d K),
        logPlusNorm (complexIndependentJet q.2 (F q.1) x)
      ≤ ((Finset.univ : Finset (Fin s)).product (jetWords d K)).card
        * (C₁ * S + C₀) := by
    have hle : ∑ q ∈ (Finset.univ : Finset (Fin s)).product (jetWords d K),
          logPlusNorm (complexIndependentJet q.2 (F q.1) x)
        ≤ ∑ q ∈ (Finset.univ : Finset (Fin s)).product (jetWords d K),
          (C₁ * S + C₀) :=
      Finset.sum_le_sum (fun q hq => hIn q.1 q.2
        ((Finset.mem_product.mp hq).2))
    have hconst : (∑ q ∈ (Finset.univ : Finset (Fin s)).product (jetWords d K),
          (C₁ * S + C₀))
        = ((Finset.univ : Finset (Fin s)).product (jetWords d K)).card
          * (C₁ * S + C₀) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst] at hle
    exact hle
  have hd : (0 : ℝ) ≤ (polyBoundD p : ℝ) := Nat.cast_nonneg _
  have h2 : ((Finset.univ : Finset (Fin s)).product (jetWords d K)).card * Real.log 2
        + ∑ q ∈ (Finset.univ : Finset (Fin s)).product (jetWords d K),
          logPlusNorm (complexIndependentJet q.2 (F q.1) x)
      ≤ ((Finset.univ : Finset (Fin s)).product (jetWords d K)).card * Real.log 2
        + ((Finset.univ : Finset (Fin s)).product (jetWords d K)).card * (C₁ * S + C₀) :=
    add_le_add (le_refl _) hsum
  exact le_trans h1
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h2 hd))

/-- Every independent jet of a `C^∞` function is `C^∞` on the same domain. -/
theorem smooth_jet_contDiffOn {d : ℕ} (F : ComplexSpace d → ℂ)
    (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F D) :
    ∀ (u : List (ComplexDerivativeSlot d)),
    ContDiffOn ℝ (⊤ : ℕ∞) (complexIndependentJet u F) D := by
  intro u
  induction u with
  | nil => exact hF
  | cons slot rest ih =>
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (complexIndependentJet rest F)) D :=
      ih.fderiv_of_isOpen hD (by simp)
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => fderiv ℝ (complexIndependentJet rest F) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1))) D :=
      h1.clm_apply contDiffOn_const
    exact h2

/-- Every independent jet of a `C^∞` function is differentiable at every
domain point. Discharges all transfer side conditions from smoothness. -/
theorem smooth_jets_differentiable {d : ℕ} (F : ComplexSpace d → ℂ)
    (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F D) :
    ∀ (u : List (ComplexDerivativeSlot d)) (y : ComplexSpace d), y ∈ D →
    DifferentiableAt ℝ (complexIndependentJet u F) y := by
  intro u y hy
  have hC := smooth_jet_contDiffOn F D hD hF u
  have hDiffOn := hC.differentiableOn (by simp)
  exact hDiffOn.differentiableAt (hD.mem_nhds hy)

/-- Input raw jets are differentiable on any open subdomain of their
intersection domain. Discharges every transfer side condition. -/
theorem polyRawJets_differentiable (sign : Bool) (α : PacketLabel m)
    (R : PolyRawRep A sign α) (D : Set (ComplexSpace (n + k)))
    (hDopen : IsOpen D) (hDsub : D ⊆ polyRawDomain A sign α R) :
    ∀ (i : Fin s) (u : List (ComplexDerivativeSlot (n + k)))
      (y : ComplexSpace (n + k)),
    y ∈ D → DifferentiableAt ℝ
      (complexIndependentJet u
        (fun y => ((A.core i).raw sign α).value (R.rep i) y)) y := by
  intro i u y hy
  have hsub : D ⊆ ((A.core i).raw sign α).domain (R.rep i) := by
    refine Set.Subset.trans hDsub ?_
    simp only [polyRawDomain]
    exact Set.iInter_subset _ i
  exact smooth_jets_differentiable _
    D hDopen ((((A.core i).raw sign α).smooth (R.rep i)).mono hsub) u y hy

/-- Input-case Q raw evaluation from coherent input evaluations: jets are
reused from the selected input; reps are assembled across the tuple. -/
def polyRawEval_input_liftedEvaluation (i : Fin s) (sign : Bool)
    (α : PacketLabel m) {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E_domain : Fin s → Set ℂ)
    (E : ∀ j, LiftedEvaluation ((A.core j).raw sign α) (E_domain j) T.input)
    (L : Tag) (hL : ∀ j, (E j).lift = L) :
    LiftedEvaluation (polyRawEval A (.input i) sign α) (⋂ j, E_domain j)
      T.input where
  lift := L
  jet := fun word w => (E i).jet word w
  locally_represented := by
    intro z hz
    have hmem : ∀ j, z ∈ E_domain j :=
      fun j => Set.mem_iInter.mp hz j
    have hloc : ∀ j, ∃ W : Set ℂ,
        ∃ r : ((A.core j).raw sign α).Representative,
        IsOpen W ∧ z ∈ W ∧ ((A.core j).raw sign α).tag r = L ∧
        (∀ w ∈ W ∩ E_domain j, T.input w ∈ ((A.core j).raw sign α).domain r ∧
          ∀ word, (E j).jet word w
            = complexIndependentJet word
              (((A.core j).raw sign α).value r) (T.input w)) := by
      intro j
      obtain ⟨W, r, hWo, hzW, htag, hrep⟩ := (E j).locally_represented z (hmem j)
      exact ⟨W, r, hWo, hzW, htag.trans (hL j), hrep⟩
    choose W reps H using hloc
    refine ⟨⋂ j, W j, ⟨L, fun j => reps j, fun j => (H j).2.2.1⟩,
      isOpen_iInter_of_finite fun j => (H j).1,
      Set.mem_iInter.mpr fun j => (H j).2.1, rfl, fun w hw => ?_⟩
    obtain ⟨hwW, hwD⟩ := (Set.mem_inter_iff _ _ _).mp hw
    have hmemW : ∀ j, w ∈ W j := fun j => Set.mem_iInter.mp hwW j
    have hmemD : ∀ j, w ∈ E_domain j := fun j => Set.mem_iInter.mp hwD j
    refine ⟨?_, ?_⟩
    · show T.input w ∈ polyRawDomain A sign α
          ⟨L, fun j => reps j, fun j => (H j).2.2.1⟩
      simp only [polyRawDomain, Set.mem_iInter]
      intro j
      exact ((H j).2.2.2 w ⟨hmemW j, hmemD j⟩).1
    · intro word
      have hval : (polyRawEval A (PacketPolynomial.input i) sign α).value
            ⟨L, fun j => reps j, fun j => (H j).2.2.1⟩
          = ((A.core i).raw sign α).value (reps i) := funext fun y => rfl
      have hagree := ((H i).2.2.2 w ⟨hmemW i, hmemD i⟩).2 word
      rw [hval]
      exact hagree

/-- Const-case Q raw evaluation: jets are the constant/zero values, reps are
assembled across the tuple as in the input case. -/
def polyRawConst_liftedEvaluation (z : ℂ) (sign : Bool)
    (α : PacketLabel m) {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E_domain : Fin s → Set ℂ)
    (E : ∀ j, LiftedEvaluation ((A.core j).raw sign α) (E_domain j) T.input)
    (L : Tag) (hL : ∀ j, (E j).lift = L) :
    LiftedEvaluation (polyRawConst A z sign α) (⋂ j, E_domain j) T.input where
  lift := L
  jet := fun word w => if word = [] then (if α.2 = 0 then z else 0) else 0
  locally_represented := by
    intro q hq
    have hmem : ∀ j, q ∈ E_domain j :=
      fun j => Set.mem_iInter.mp hq j
    have hloc : ∀ j, ∃ W : Set ℂ,
        ∃ r : ((A.core j).raw sign α).Representative,
        IsOpen W ∧ q ∈ W ∧ ((A.core j).raw sign α).tag r = L ∧
        (∀ w ∈ W ∩ E_domain j, T.input w ∈ ((A.core j).raw sign α).domain r ∧
          ∀ word, (E j).jet word w
            = complexIndependentJet word
              (((A.core j).raw sign α).value r) (T.input w)) := by
      intro j
      obtain ⟨W, r, hWo, hzW, htag, hrep⟩ := (E j).locally_represented q (hmem j)
      exact ⟨W, r, hWo, hzW, htag.trans (hL j), hrep⟩
    choose W reps H using hloc
    refine ⟨⋂ j, W j, ⟨L, fun j => reps j, fun j => (H j).2.2.1⟩,
      isOpen_iInter_of_finite fun j => (H j).1,
      Set.mem_iInter.mpr fun j => (H j).2.1, rfl, fun w hw => ?_⟩
    obtain ⟨hwW, hwD⟩ := (Set.mem_inter_iff _ _ _).mp hw
    have hmemW : ∀ j, w ∈ W j := fun j => Set.mem_iInter.mp hwW j
    have hmemD : ∀ j, w ∈ E_domain j := fun j => Set.mem_iInter.mp hwD j
    refine ⟨?_, ?_⟩
    · show T.input w ∈ polyRawDomain A sign α
          ⟨L, fun j => reps j, fun j => (H j).2.2.1⟩
      simp only [polyRawDomain, Set.mem_iInter]
      intro j
      exact ((H j).2.2.2 w ⟨hmemW j, hmemD j⟩).1
    · intro word
      have hfun : (polyRawConst A z sign α).value
            ⟨L, fun j => reps j, fun j => (H j).2.2.1⟩
          = fun _ => (if α.2 = 0 then z else 0) := rfl
      by_cases hnil : word = []
      · subst hnil
        rfl
      · rw [hfun]
        simp only [hnil, ite_false]
        exact (complexIndependentJet_const word _ _ hnil).symm

/-- Add-case evaluation: sums of sub-evaluations with a common lift,
jets split by the exact add rule. -/
def liftedAdd_liftedEvaluation (FF GG : LiftedFunction Tag (n + k))
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (DF DG : Set ℂ)
    (EF : LiftedEvaluation FF DF T.input) (EG : LiftedEvaluation GG DG T.input)
    (hL : EF.lift = EG.lift) :
    LiftedEvaluation (liftedAdd FF GG) (DF ∩ DG) T.input where
  lift := EF.lift
  jet := fun word w => EF.jet word w + EG.jet word w
  locally_represented := by
    intro z hz
    obtain ⟨hzF, hzG⟩ := (Set.mem_inter_iff _ _ _).mp hz
    obtain ⟨WF, rF, hWoF, hzWF, htagF, hrepF⟩ := EF.locally_represented z hzF
    obtain ⟨WG, rG, hWoG, hzWG, htagG, hrepG⟩ := EG.locally_represented z hzG
    refine ⟨WF ∩ WG, ⟨EF.lift, rF, rG, htagF, htagG.trans hL.symm⟩,
      hWoF.inter hWoG,
      (Set.mem_inter_iff _ _ _).mpr ⟨hzWF, hzWG⟩, rfl, fun w hw => ?_⟩
    obtain ⟨hwW, hwD⟩ := (Set.mem_inter_iff _ _ _).mp hw
    obtain ⟨hwWF, hwWG⟩ := (Set.mem_inter_iff _ _ _).mp hwW
    obtain ⟨hwDF, hwDG⟩ := (Set.mem_inter_iff _ _ _).mp hwD
    have hDopen : IsOpen (FF.domain rF ∩ GG.domain rG) :=
      (FF.domain_open rF).inter (GG.domain_open rG)
    have hDF : ∀ (u : List (ComplexDerivativeSlot (n + k)))
        (y : ComplexSpace (n + k)), y ∈ FF.domain rF ∩ GG.domain rG →
        DifferentiableAt ℝ (complexIndependentJet u (FF.value rF)) y :=
      fun u y hy => smooth_jets_differentiable _ _ hDopen
        (((FF.smooth rF)).mono Set.inter_subset_left) u y hy
    have hDG : ∀ (u : List (ComplexDerivativeSlot (n + k)))
        (y : ComplexSpace (n + k)), y ∈ FF.domain rF ∩ GG.domain rG →
        DifferentiableAt ℝ (complexIndependentJet u (GG.value rG)) y :=
      fun u y hy => smooth_jets_differentiable _ _ hDopen
        (((GG.smooth rG)).mono Set.inter_subset_right) u y hy
    have hFmem : T.input w ∈ FF.domain rF := (hrepF w ⟨hwWF, hwDF⟩).1
    have hGmem : T.input w ∈ GG.domain rG := (hrepG w ⟨hwWG, hwDG⟩).1
    have hmemD : T.input w ∈ FF.domain rF ∩ GG.domain rG :=
      (Set.mem_inter_iff _ _ _).mpr ⟨hFmem, hGmem⟩
    refine ⟨?_, ?_⟩
    · show T.input w ∈ (liftedAdd FF GG).domain
          ⟨EF.lift, rF, rG, htagF, htagG.trans hL.symm⟩
      exact hmemD
    · intro word
      have hval : (liftedAdd FF GG).value
            ⟨EF.lift, rF, rG, htagF, htagG.trans hL.symm⟩
          = (fun y => FF.value rF y + GG.value rG y) := rfl
      have hFjet := (hrepF w ⟨hwWF, hwDF⟩).2 word
      have hGjet := (hrepG w ⟨hwWG, hwDG⟩).2 word
      have hadd := complexIndependentJet_add_all word (FF.value rF) (GG.value rG)
        _ hDopen hDF hDG (T.input w) hmemD
      rw [hval]
      rw [hadd]
      exact congrArg₂ (· + ·) hFjet hGjet

/-- Restrict an evaluation to a smaller domain (reps and jets unchanged). -/
def liftedEvaluation_restrict {d : ℕ} {g : LiftedFunction Tag d}
    {D D' : Set ℂ} {input : ℂ → ComplexSpace d}
    (E : LiftedEvaluation g D input) (hsub : D' ⊆ D) :
    LiftedEvaluation g D' input where
  lift := E.lift
  jet := E.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hWo, hzW, htag, hrep⟩ := E.locally_represented z (hsub hz)
    exact ⟨W, r, hWo, hzW, htag,
      fun w hw => hrep w ⟨hw.1, hsub hw.2⟩⟩

/-- Common evaluation domain: intersection over all inputs and labels. -/
def qEvalDomain (E_domain : Fin s → Bool → PacketLabel m → Set ℂ) : Set ℂ :=
  ⋂ j, ⋂ sign, ⋂ α, E_domain j sign α

/-- Family raw evaluations by recursion: constants and inputs from the
input evaluations, sums by `AddRep`, products by raw fibers. All share
one domain and one lift. -/
def polyRawFamily_evalAux (p : PacketPolynomial s)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E_domain : Fin s → Bool → PacketLabel m → Set ℂ)
    (E : ∀ j sign' α', LiftedEvaluation ((A.core j).raw sign' α')
      (E_domain j sign' α') T.input)
    (L : Tag) (hL : ∀ j sign' α', (E j sign' α').lift = L) :
    ∀ (sign : Bool) (α : PacketLabel m),
    Σ' (Eval : LiftedEvaluation ((polyRawFamily A p).raw sign α)
      (qEvalDomain E_domain) T.input), Eval.lift = L := by
  induction p with
  | constant z =>
    intro sign α
    have hsub : qEvalDomain E_domain ⊆ ⋂ j, E_domain j sign α := by
      intro x hx
      simp only [qEvalDomain, Set.mem_iInter] at hx ⊢
      intro j
      exact hx j sign α
    exact ⟨liftedEvaluation_restrict
      (polyRawConst_liftedEvaluation z sign α (fun j => E_domain j sign α)
        (fun j => E j sign α) L (fun j => hL j sign α)) hsub, rfl⟩
  | input i =>
    intro sign α
    have hsub : qEvalDomain E_domain ⊆ ⋂ j, E_domain j sign α := by
      intro x hx
      simp only [qEvalDomain, Set.mem_iInter] at hx ⊢
      intro j
      exact hx j sign α
    exact ⟨liftedEvaluation_restrict
      (polyRawEval_input_liftedEvaluation i sign α (fun j => E_domain j sign α)
        (fun j => E j sign α) L (fun j => hL j sign α)) hsub, rfl⟩
  | add f g ihf ihg =>
    intro sign α
    obtain ⟨EF, hF⟩ := ihf sign α
    obtain ⟨EG, hG⟩ := ihg sign α
    have hL' : EF.lift = EG.lift := hF.trans hG.symm
    refine ⟨liftedEvaluation_restrict
      (liftedAdd_liftedEvaluation _ _ _ _ EF EG hL')
      (fun x hx => ⟨hx, hx⟩), ?_⟩
    exact hF
  | mul f g ihf ihg =>
    intro sign α
    exact ⟨rawProductEvaluation (polyRawFamily A f) (polyRawFamily A g)
      sign α.1 α.2 (qEvalDomain E_domain) T.input L
      (fun q => (ihf sign ⟨α.1, q.val.1⟩).1)
      (fun q => (ihg sign ⟨α.1, q.val.2⟩).1)
      (fun q => (ihf sign ⟨α.1, q.val.1⟩).2)
      (fun q => (ihg sign ⟨α.1, q.val.2⟩).2), rfl⟩

/-- Explicit linear growth form: under uniform input bounds, the output jet
obeys `Cout₀ + Cout₁ * S` with constants depending only on the polynomial,
depth and input constants (controlled-family uniformity for `raw_growth`). -/
theorem polyRawGrowth_transfer {d : ℕ} (p : PacketPolynomial s)
    (F : Fin s → ComplexSpace d → ℂ)
    (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hF : ∀ i u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u (F i)) y)
    (K : ℕ) (w : List (ComplexDerivativeSlot d)) (hw : w.length ≤ K)
    (x : ComplexSpace d) (hx : x ∈ D) (S C₁ C₀ : ℝ)
    (hIn : ∀ (i : Fin s) (u : List (ComplexDerivativeSlot d)), u ∈ jetWords d K →
      logPlusNorm (complexIndependentJet u (F i) x) ≤ C₁ * S + C₀) :
    logPlusNorm (complexIndependentJet w (fun y => p.eval fun i => F i y) x)
      ≤ (Real.log (polyJetBoundC K p) + polyBoundD p *
          (((Finset.univ : Finset (Fin s)).product (jetWords d K)).card * Real.log 2
            + ((Finset.univ : Finset (Fin s)).product (jetWords d K)).card * C₀))
        + (polyBoundD p *
          (((Finset.univ : Finset (Fin s)).product (jetWords d K)).card * C₁)) * S := by
  have hT := polyJetLogPlusNorm_transfer p F D hD hF K w hw x hx S C₁ C₀ hIn
  calc logPlusNorm (complexIndependentJet w (fun y => p.eval fun i => F i y) x)
      ≤ Real.log (polyJetBoundC K p) + polyBoundD p *
        (((Finset.univ : Finset (Fin s)).product (jetWords d K)).card * Real.log 2
          + ((Finset.univ : Finset (Fin s)).product (jetWords d K)).card
            * (C₁ * S + C₀)) := hT
    _ = (Real.log (polyJetBoundC K p) + polyBoundD p *
          (((Finset.univ : Finset (Fin s)).product (jetWords d K)).card * Real.log 2
            + ((Finset.univ : Finset (Fin s)).product (jetWords d K)).card * C₀))
        + (polyBoundD p *
          (((Finset.univ : Finset (Fin s)).product (jetWords d K)).card * C₁)) * S := by
      ring

/-- Full Q packet evaluation: backgrounds, logarithms, cutoffs and lifts
reused from a constant-lift C evaluation; raws from the family recursion
restricted to the chosen domains; requested coverage as hypotheses. -/
def polyPacketEvaluation {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E_C : PacketEvaluation C T) (L : Tag)
    (hLconst : ∀ sign j, E_C.lift sign j = L)
    (hLterminal : ∀ sign, E_C.terminalLift sign = L)
    (E_domain : Fin s → Bool → PacketLabel m → Set ℂ)
    (E : ∀ j sign' α', LiftedEvaluation ((A.core j).raw sign' α')
      (E_domain j sign' α') T.input)
    (hL : ∀ j sign' α', (E j sign' α').lift = L)
    (QD : Bool → PacketLabel m → Set ℂ)
    (hQDopen : ∀ sign α, IsOpen (QD sign α))
    (hQDband : ∀ sign (j : Fin m) (α : Space j.val),
      (sign, ⟨j.castSucc, α⟩) ∈ R.labels →
        (T.geometry.room sign j).domain ⊆ QD sign ⟨j.castSucc, α⟩)
    (hQDuses : ∀ u ∈ R.domainUses,
      let region := match u.region with
        | .band => (T.geometry.room u.sign u.owner).domain
        | .collar => (T.geometry.room u.sign u.owner).collar
        | .fringe => (T.geometry.room u.sign u.owner).fringe
      match u.backgroundNode with
      | none => region ⊆ QD u.sign u.label
      | some l => region ⊆ E_C.backgroundRawDomain l u.sign u.label)
    (hQDsub : ∀ sign α, QD sign α ⊆ qEvalDomain E_domain) :
    PacketEvaluation (polyPacketCore A p) T where
  domain := QD
  domain_open := hQDopen
  raw := fun sign α => liftedEvaluation_restrict
    ((polyRawFamily_evalAux p E_domain E L hL sign α).1) (hQDsub sign α)
  coverageThreshold := ⟨[]⟩
  coverage_ready := Eventually.of_forall fun _ _ he => by cases he
  requested_band := fun sign j α hl _ hz => hQDband sign j α hl hz.1.1
  lift := fun _ _ => L
  root_lifts := rfl
  raw_lift := fun sign j α =>
    (polyRawFamily_evalAux p E_domain E L hL sign ⟨j.castSucc, α⟩).2
  background := fun sign j l => E_C.background sign j l
  logarithm := fun sign j l => E_C.logarithm sign j l
  background_lift := fun sign j l =>
    (E_C.background_lift sign j l).trans (hLconst sign j)
  logarithm_lift := fun sign j l =>
    (E_C.logarithm_lift sign j l).trans (hLconst sign j)
  background_identity := fun sign j l => E_C.background_identity sign j l
  logarithm_identity := fun sign j l => E_C.logarithm_identity sign j l
  backgroundRawDomain := fun l sign α => E_C.backgroundRawDomain l sign α
  backgroundRawDomain_open := fun l sign α => E_C.backgroundRawDomain_open l sign α
  backgroundRaw := fun l sign α => E_C.backgroundRaw l sign α
  backgroundRaw_lift := fun l sign j α =>
    (E_C.backgroundRaw_lift l sign j α).trans (hLconst sign j)
  terminalLift := fun _ => L
  raw_terminal_lift := fun sign ν =>
    (polyRawFamily_evalAux p E_domain E L hL sign (PacketLabel.leaf m ν)).2
  backgroundRaw_terminal_lift := fun l sign ν =>
    (E_C.backgroundRaw_terminal_lift l sign ν).trans (hLterminal sign)
  background_zero_prefix := fun l sign j => E_C.background_zero_prefix l sign j
  background_zero_value := fun l sign j => E_C.background_zero_value l sign j
  requested_domains := by
    intro u hu
    have h := hQDuses u hu
    cases hn : u.backgroundNode <;> simp only [hn] at h ⊢
    all_goals
      intro _ z hz
      apply h
      have hr := hz.1
      cases he : u.region <;> rw [he] at hr <;> first | exact hr | exact hr.1
  cutoffDomain := fun c => E_C.cutoffDomain c
  cutoff := fun c => E_C.cutoff c

/-- Leibniz split pairs are sublists of the word. -/
theorem wordSplits_sublist {d : ℕ} (w : List (ComplexDerivativeSlot d)) :
    ∀ p ∈ wordSplits w,
      List.Sublist p.1 w ∧ List.Sublist p.2 w := by
  induction w with
  | nil =>
    intro p hp
    simp only [wordSplits, List.mem_singleton] at hp
    subst hp
    exact ⟨List.Sublist.refl _, List.Sublist.refl _⟩
  | cons slot rest ih =>
    intro p hp
    simp only [wordSplits, List.mem_append, List.mem_map] at hp
    obtain (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) := hp
    · have hq := ih q hq
      exact ⟨hq.1.cons_cons slot, hq.2.cons slot⟩
    · have hq := ih q hq
      exact ⟨hq.1.cons slot, hq.2.cons_cons slot⟩

/-- Transport tests across equal workings (shared tests under compatibility). -/
def packetTest_transport {W₁ W₂ : PacketRequest m n k b} (h : W₁ = W₂)
    (T : PacketTest F n b W₁) : PacketTest F n b W₂ := by
  cases h
  exact T

/-- Transport controlled families across equal workings. -/
def controlledFamily_transport {W₁ W₂ : PacketRequest m n k b}
    {ι : Type} (h : W₁ = W₂)
    (A : ControlledPacketTests F b W₁ ι) : ControlledPacketTests F b W₂ ι := by
  cases h
  exact A

/-- Transport a test together with its evaluation across equal workings. -/
def packetTestEvaluation_transport {W₁ W₂ : PacketRequest m n k b}
    {T₁ : PacketTest F n b W₁} (h : W₁ = W₂)
    (E : PacketEvaluation C T₁) :
    Σ' (T₂ : PacketTest F n b W₂), PacketEvaluation C T₂ := by
  cases h
  exact ⟨T₁, E⟩

/-- Extract an input evaluation from a uniform-rep Q seed evaluation:
rep coverage projects through, jets are canonical. -/
def polyRawRep_extractInputEval (i : Fin s) (sign : Bool)
    (α : PacketLabel m) {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (g : LiftedFunction Tag (n + k))
    (proj : g.Representative → PolyRawRep A sign α)
    (htag : ∀ r, g.tag r = (proj r).lift)
    (hdom : ∀ (r : g.Representative) (x : ComplexSpace (n + k)),
      x ∈ g.domain r →
      ∀ j, x ∈ ((A.core j).raw sign α).domain ((proj r).rep j))
    (DQ : Set ℂ) (EQ : LiftedEvaluation g DQ T.input) :
    LiftedEvaluation ((A.core i).raw sign α) DQ T.input :=
  evaluationOfLocalCoverage _ DQ T.input EQ.lift (fun z hz => by
    obtain ⟨W, r, hWo, hzW, htagr, hrep⟩ := EQ.locally_represented z hz
    refine ⟨W, (proj r).rep i, hWo, hzW, ?_, ?_⟩
    · exact ((proj r).coherent i).trans ((htag r).symm.trans htagr)
    · intro w hw
      have h1 := (hrep w hw).1
      exact hdom r _ h1 i)

/-- Input seeds from input-case Q seeds (identity projection). -/
def polyRawEval_inputSeed_inputEval (i : Fin s) (sign : Bool)
    (α : PacketLabel m) {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (DQ : Set ℂ)
    (EQ : LiftedEvaluation (polyRawEval A (.input i) sign α) DQ T.input) (j : Fin s) :
    LiftedEvaluation ((A.core j).raw sign α) DQ T.input :=
  polyRawRep_extractInputEval j sign α (polyRawEval A (.input i) sign α)
    (fun r => r) (fun _ => rfl)
    (fun r x hx k => Set.mem_iInter.mp
      (show x ∈ polyRawDomain A sign α r from hx) k) DQ EQ

/-- Input seeds from const-case Q seeds (identity projection). -/
def polyRawConst_inputSeed_inputEval (z : ℂ) (sign : Bool)
    (α : PacketLabel m) {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (DQ : Set ℂ)
    (EQ : LiftedEvaluation (polyRawConst A z sign α) DQ T.input) (j : Fin s) :
    LiftedEvaluation ((A.core j).raw sign α) DQ T.input :=
  polyRawRep_extractInputEval j sign α (polyRawConst A z sign α)
    (fun r => r) (fun _ => rfl)
    (fun r x hx k => Set.mem_iInter.mp
      (show x ∈ polyRawDomain A sign α r from hx) k) DQ EQ

/-- Rep descent base: uniform reps project to input reps directly. -/
theorem polyRepDescentBase (sign : Bool) (α : PacketLabel m)
    (R : PolyRawRep A sign α) :
    ∃ (r : ∀ j, ((A.core j).raw sign α).Representative),
    (∀ j, ((A.core j).raw sign α).tag (r j) = R.lift) ∧
    ∀ x ∈ polyRawDomain A sign α R,
      ∀ j, x ∈ ((A.core j).raw sign α).domain (r j) := by
  exact ⟨fun j => R.rep j, fun j => R.coherent j, fun x hx j =>
    Set.mem_iInter.mp hx j⟩

/-- Rep descent step for sums: reuse the left subfamily descent. -/
theorem addRepDescentStep (f g : PacketPolynomial s) (sign : Bool)
    (α : PacketLabel m)
    (df : ∀ (R : ((polyRawFamily A f).raw sign α).Representative),
      ∃ (r : ∀ j, ((A.core j).raw sign α).Representative),
      (∀ j, ((A.core j).raw sign α).tag (r j)
        = ((polyRawFamily A f).raw sign α).tag R) ∧
      ∀ x ∈ ((polyRawFamily A f).raw sign α).domain R,
        ∀ j, x ∈ ((A.core j).raw sign α).domain (r j))
    (R : AddRep ((polyRawFamily A f).raw sign α)
      ((polyRawFamily A g).raw sign α)) :
    ∃ (r : ∀ j, ((A.core j).raw sign α).Representative),
    (∀ j, ((A.core j).raw sign α).tag (r j)
      = (liftedAdd ((polyRawFamily A f).raw sign α)
        ((polyRawFamily A g).raw sign α)).tag R) ∧
    ∀ x ∈ (liftedAdd ((polyRawFamily A f).raw sign α)
      ((polyRawFamily A g).raw sign α)).domain R,
      ∀ j, x ∈ ((A.core j).raw sign α).domain (r j) := by
  obtain ⟨r, htag, hdom⟩ := df R.repF
  refine ⟨r, fun j => (htag j).trans R.coherentF, fun x hx j => ?_⟩
  exact hdom x hx.1 j

/-- Forgetful ordinary-test transport to smaller jet orders (same data,
weakened slow-jet bound). -/
def ordinaryTest_transport {N₁ N₂ : ℕ} (h : N₂ ≤ N₁)
    (O : OrdinaryTest n b N₁) : OrdinaryTest n b N₂ where
  domain := O.domain
  domain_open := O.domain_open
  value := O.value
  holomorphic := O.holomorphic
  real_symmetric := O.real_symmetric
  start := O.start
  halfWidth := O.halfWidth
  halfWidth_positive := O.halfWidth_positive
  forward_domain := O.forward_domain
  real_reference := O.real_reference
  real_agreement := O.real_agreement
  return_to_germ := O.return_to_germ
  slow_jets := fun j a ha0 haN => O.slow_jets j a ha0 (haN.trans h)

/-- Transport a test to the smaller order and restrict its rooms at the new cut. -/
def packetTest_refineTransport {Wq Win : PacketRequest m n k b}
    (h : Win.Refines Wq) (T : PacketTest F n b Wq) :
    PacketTest F n b Win := T.weaken h

/-- Transport background controls across equal Taylor orders (same data,
order hypotheses rewritten). -/
def controlledBackground_transport {Nq Nin : ℕ} (h : Nq = Nin)
    (B : ControlledBackground Nq) : ControlledBackground Nin where
  domain := B.domain
  domain_open := B.domain_open
  reference := B.reference
  value := B.value
  smooth := by subst h; exact B.smooth
  reference_smooth := by subst h; exact B.reference_smooth
  constant := B.constant
  constant_positive := B.constant_positive
  comparison := by
    subst h
    exact B.comparison
  real_jet_bound := by
    subst h
    exact B.real_jet_bound

/-- Forgetful family transport down a refinement under equal Taylor orders
(same tests transported, same thresholds and bounds; background data
rewritten; jet orders need only the refinement inequality). -/
def controlledFamily_refineTransport {Wq Win : PacketRequest m n k b}
    {ι : Type} (href : Win.Refines Wq)
    (htaylor : Wq.taylorOrder = Win.taylorOrder)
    (A : ControlledPacketTests F b Wq ι) : ControlledPacketTests F b Win ι :=
  A.weaken href htaylor.symm

/-- Jets distribute over finite sums on an open domain. -/
theorem complexIndependentJet_finsum {d : ℕ} {ι : Type*}
    (S : Finset ι) (F : ι → ComplexSpace d → ℂ)
    (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hF : ∀ p ∈ S, ∀ (u : List (ComplexDerivativeSlot d)) (y : ComplexSpace d),
      y ∈ D → DifferentiableAt ℝ (complexIndependentJet u (F p)) y) :
    ∀ (w : List (ComplexDerivativeSlot d)) (x : ComplexSpace d), x ∈ D →
    complexIndependentJet w (fun y => ∑ p ∈ S, F p y) x
      = ∑ p ∈ S, complexIndependentJet w (F p) x := by
  intro w
  induction w with
  | nil =>
    intro x _
    rfl
  | cons slot rest ih =>
    intro x hx
    have hnear : complexIndependentJet rest (fun y => ∑ p ∈ S, F p y)
        =ᶠ[𝓝 x] fun y => ∑ p ∈ S, complexIndependentJet rest (F p) y := by
      filter_upwards [hD.mem_nhds hx] with y hy
      exact ih y hy
    have hdiff : ∀ p ∈ S, DifferentiableAt ℝ
        (complexIndependentJet rest (F p)) x :=
      fun p hp => hF p hp rest x hx
    show fderiv ℝ (complexIndependentJet rest (fun y => ∑ p ∈ S, F p y)) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1))
      = ∑ p ∈ S, fderiv ℝ (complexIndependentJet rest (F p)) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1))
    rw [hnear.fderiv_eq, fderiv_fun_sum hdiff]
    exact sum_apply _ _ _

/-- Norm form of finite-sum jet splitting. -/
theorem complexIndependentJet_finsum_norm {d : ℕ} {ι : Type*}
    (S : Finset ι) (F : ι → ComplexSpace d → ℂ)
    (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hF : ∀ p ∈ S, ∀ (u : List (ComplexDerivativeSlot d)) (y : ComplexSpace d),
      y ∈ D → DifferentiableAt ℝ (complexIndependentJet u (F p)) y) :
    ∀ (w : List (ComplexDerivativeSlot d)) (x : ComplexSpace d), x ∈ D →
    ‖complexIndependentJet w (fun y => ∑ p ∈ S, F p y) x‖
      ≤ ∑ p ∈ S, ‖complexIndependentJet w (F p) x‖ := by
  intro w x hx
  have hident := complexIndependentJet_finsum S F D hD hF w x hx
  rw [hident]
  exact norm_sum_le S _

/-- Comparison coverage transfers across transported families when the
target comparison list is covered by the source list. -/
theorem covers_transport {Wq Win : PacketRequest m n k b}
    {ι : Type} (A : ControlledPacketTests F b Wq ι)
    (Qcomp Icomp : List (RateExpression m))
    (hcov : A.Covers Qcomp) (hsub : ∀ e ∈ Icomp, e ∈ Qcomp)
    (B : ControlledPacketTests F b Win ι) (hth : B.threshold = A.threshold) :
    B.Covers Icomp := by
  intro e he
  obtain ⟨t, ht, rfl⟩ := hcov e (hsub e he)
  refine ⟨t, ?_, rfl⟩
  rw [hth]
  exact ht

/-- Logarithm splits over `max` for positive arguments. -/
theorem log_max_eq {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    Real.log (max X Y) = max (Real.log X) (Real.log Y) := by
  rcases le_total X Y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hX h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hY h)]

/-- `logPlusNorm` of a sum is controlled by the summands plus `log 2`. -/
theorem logPlusNorm_add_le (a b : ℂ) :
    logPlusNorm (a + b) ≤ Real.log 2
      + max (logPlusNorm a) (logPlusNorm b) := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hMge : (1 : ℝ) ≤ max (max 1 ‖a‖) (max 1 ‖b‖) :=
    le_trans (le_max_left 1 ‖a‖) (le_max_left _ _)
  have hbound : max 1 ‖a + b‖ ≤ 2 * max (max 1 ‖a‖) (max 1 ‖b‖) := by
    apply max_le _ _
    · linarith
    · have e1 : ‖a‖ ≤ max (max 1 ‖a‖) (max 1 ‖b‖) :=
        le_trans (le_max_right 1 ‖a‖) (le_max_left _ _)
      have e2 : ‖b‖ ≤ max (max 1 ‖a‖) (max 1 ‖b‖) :=
        le_trans (le_max_right 1 ‖b‖) (le_max_right _ _)
      linarith [h1]
  have hpos : (0 : ℝ) < max 1 ‖a + b‖ := by
    linarith [le_max_left (1 : ℝ) ‖a + b‖]
  have hMpos : (0 : ℝ) < max (max 1 ‖a‖) (max 1 ‖b‖) := by linarith [hMge]
  have hlog : Real.log (max 1 ‖a + b‖)
      ≤ Real.log (2 * max (max 1 ‖a‖) (max 1 ‖b‖)) :=
    Real.log_le_log hpos hbound
  have hexpand : Real.log (2 * max (max 1 ‖a‖) (max 1 ‖b‖))
      = Real.log 2 + max (logPlusNorm a) (logPlusNorm b) := by
    have ha : (0 : ℝ) < max 1 ‖a‖ := by
      linarith [le_max_left (1 : ℝ) ‖a‖]
    have hb : (0 : ℝ) < max 1 ‖b‖ := by
      linarith [le_max_left (1 : ℝ) ‖b‖]
    have e1 : logPlusNorm a = Real.log (max 1 ‖a‖) := rfl
    have e2 : logPlusNorm b = Real.log (max 1 ‖b‖) := rfl
    rw [Real.log_mul (by norm_num) (ne_of_gt hMpos),
      log_max_eq ha hb, e1, e2]
  show Real.log (max 1 ‖a + b‖) ≤ _
  exact hlog.trans hexpand.le

/-- `logPlusNorm` of a product splits additively. -/
theorem logPlusNorm_mul_le (a b : ℂ) :
    logPlusNorm (a * b) ≤ logPlusNorm a + logPlusNorm b := by
  have h1 : max 1 ‖a * b‖ ≤ max 1 ‖a‖ * max 1 ‖b‖ := by
    rcases le_total (1 : ℝ) ‖a * b‖ with h | h
    · rw [max_eq_right h, norm_mul]
      exact mul_le_mul (le_max_right 1 _) (le_max_right 1 _) (norm_nonneg _)
        (by linarith [le_max_left (1 : ℝ) ‖a‖])
    · rw [max_eq_left h]
      have g1 : (1 : ℝ) ≤ max 1 ‖a‖ := le_max_left 1 ‖a‖
      have g2 : (1 : ℝ) ≤ max 1 ‖b‖ := le_max_left 1 ‖b‖
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ max 1 ‖a‖ * max 1 ‖b‖ :=
          mul_le_mul g1 g2 (by norm_num) (by linarith)
  have hpos : (0 : ℝ) < max 1 ‖a * b‖ := by
    linarith [le_max_left (1 : ℝ) ‖a * b‖]
  calc logPlusNorm (a * b) = Real.log (max 1 ‖a * b‖) := rfl
    _ ≤ Real.log (max 1 ‖a‖ * max 1 ‖b‖) := Real.log_le_log hpos h1
    _ = logPlusNorm a + logPlusNorm b := by
        have ha : (0 : ℝ) < max 1 ‖a‖ := by
          linarith [le_max_left (1 : ℝ) ‖a‖]
        have hb : (0 : ℝ) < max 1 ‖b‖ := by
          linarith [le_max_left (1 : ℝ) ‖b‖]
        have e1 : logPlusNorm a = Real.log (max 1 ‖a‖) := rfl
        have e2 : logPlusNorm b = Real.log (max 1 ‖b‖) := rfl
        rw [Real.log_mul (ne_of_gt ha) (ne_of_gt hb), e1, e2]

/-- Jets of a finite sum of products expand into a double sum over the
index set and Leibniz splits. -/
theorem jet_finset_sum_mul_norm {d : ℕ} {ι : Type*}
    (S : Finset ι) (F G : ι → ComplexSpace d → ℂ)
    (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hF : ∀ p ∈ S, ∀ (u : List (ComplexDerivativeSlot d)) (y : ComplexSpace d),
      y ∈ D → DifferentiableAt ℝ (complexIndependentJet u (F p)) y)
    (hG : ∀ p ∈ S, ∀ (u : List (ComplexDerivativeSlot d)) (y : ComplexSpace d),
      y ∈ D → DifferentiableAt ℝ (complexIndependentJet u (G p)) y)
    (w : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) (hx : x ∈ D) :
    ‖complexIndependentJet w (fun y => ∑ p ∈ S, F p y * G p y) x‖
      ≤ ∑ p ∈ S, (((wordSplits w).map fun q =>
        ‖complexIndependentJet q.1 (F p) x‖
        * ‖complexIndependentJet q.2 (G p) x‖).sum) := by
  have hsum : ∀ p ∈ S, ∀ (u : List (ComplexDerivativeSlot d)) (y : ComplexSpace d),
      y ∈ D → DifferentiableAt ℝ
        (complexIndependentJet u (fun z => F p z * G p z)) y := by
    intro p hp u y hy
    have hident : ∀ z ∈ D, complexIndependentJet u (fun w => F p w * G p w) z
        = (((wordSplits u).map fun q =>
          complexIndependentJet q.1 (F p) z
          * complexIndependentJet q.2 (G p) z).sum) :=
      fun z hz => complexIndependentJet_mul_all_explicit u (F p) (G p) D hD
        (hF p hp) (hG p hp) z hz
    have hdiff : DifferentiableAt ℝ (fun z => (((wordSplits u).map fun q =>
        complexIndependentJet q.1 (F p) z
        * complexIndependentJet q.2 (G p) z).sum)) y :=
      differentiableAt_list_sum_indexed (wordSplits u) (fun q =>
        (fun z => complexIndependentJet q.1 (F p) z
          * complexIndependentJet q.2 (G p) z)) y (by
        intro a ha
        exact ((hF p hp a.1 y hy).mul (hG p hp a.2 y hy)))
    have hnear : (fun z => complexIndependentJet u (fun w => F p w * G p w) z)
        =ᶠ[𝓝 y] (fun z => (((wordSplits u).map fun q =>
          complexIndependentJet q.1 (F p) z
          * complexIndependentJet q.2 (G p) z).sum)) := by
      filter_upwards [hD.mem_nhds hy] with z hz using hident z hz
    exact hdiff.congr_of_eventuallyEq hnear
  calc ‖complexIndependentJet w (fun y => ∑ p ∈ S, F p y * G p y) x‖
      ≤ ∑ p ∈ S, ‖complexIndependentJet w (fun y => F p y * G p y) x‖ := by
        have hident := complexIndependentJet_finsum S
          (fun p y => F p y * G p y) D hD hsum w x hx
        rw [hident]
        exact norm_sum_le S _
    _ ≤ ∑ p ∈ S, (((wordSplits w).map fun q =>
        ‖complexIndependentJet q.1 (F p) x‖
        * ‖complexIndependentJet q.2 (G p) x‖).sum) := by
        apply Finset.sum_le_sum
        intro p hp
        exact complexIndependentJet_mul_all_norm w (F p) (G p) D hD
          (hF p hp) (hG p hp) x hx

/-- `logPlusNorm` of a finite sum: at most `|S| * log 2` plus the sum of the
parts (induction via the two-term rule). -/
theorem logPlusNorm_sum_le {ι : Type*} (S : Finset ι) (X : ι → ℂ) :
    logPlusNorm (∑ p ∈ S, X p)
      ≤ (S.card : ℝ) * Real.log 2 + ∑ p ∈ S, logPlusNorm (X p) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul,
      add_zero, logPlusNorm, norm_zero, max_eq_left zero_le_one, Real.log_one,
      le_refl]
  · intro a s has ih
    have hadd := logPlusNorm_add_le (X a) (∑ p ∈ s, X p)
    have hmax : max (logPlusNorm (X a)) (logPlusNorm (∑ p ∈ s, X p))
        ≤ logPlusNorm (X a) + logPlusNorm (∑ p ∈ s, X p) := by
      rcases le_total (logPlusNorm (X a)) (logPlusNorm (∑ p ∈ s, X p)) with
        hle | hle
      · rw [max_eq_right hle]
        linarith [logPlusNorm_nonneg (X a)]
      · rw [max_eq_left hle]
        linarith [logPlusNorm_nonneg (∑ p ∈ s, X p)]
    have hcard : (((insert a s).card : ℕ) : ℝ) = (s.card : ℝ) + 1 := by
      rw [Finset.card_insert_of_notMem has]
      push_cast
      ring
    rw [Finset.sum_insert has, Finset.sum_insert has, hcard, add_mul, one_mul]
    have hstep : logPlusNorm (X a + ∑ p ∈ s, X p)
        ≤ Real.log 2 + (logPlusNorm (X a) + logPlusNorm (∑ p ∈ s, X p)) := by
      linarith [hadd, hmax]
    have hih : logPlusNorm (∑ p ∈ s, X p)
        ≤ (s.card : ℝ) * Real.log 2 + ∑ p ∈ s, logPlusNorm (X p) := ih
    linarith [hstep, hih]

/-- `logPlusNorm` of a list sum. -/
theorem logPlusNorm_listSum_le (l : List ℂ) :
    logPlusNorm l.sum
      ≤ (l.length : ℝ) * Real.log 2 + (l.map logPlusNorm).sum := by
  induction l with
  | nil =>
    simp only [List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul,
      List.map_nil, List.sum_nil, add_zero, logPlusNorm, norm_zero,
      max_eq_left zero_le_one, Real.log_one, le_refl]
  | cons a l ih =>
    have hadd := logPlusNorm_add_le a l.sum
    have hmax : max (logPlusNorm a) (logPlusNorm l.sum)
        ≤ logPlusNorm a + logPlusNorm l.sum := by
      rcases le_total (logPlusNorm a) (logPlusNorm l.sum) with hle | hle
      · rw [max_eq_right hle]
        linarith [logPlusNorm_nonneg a]
      · rw [max_eq_left hle]
        linarith [logPlusNorm_nonneg l.sum]
    have hcard : (((a :: l).length : ℕ) : ℝ) = (l.length : ℝ) + 1 := by
      simp only [List.length_cons]
      push_cast
      ring
    simp only [List.sum_cons, List.map_cons, List.sum_cons] at ih ⊢
    have hstep : logPlusNorm (a + l.sum)
        ≤ Real.log 2 + (logPlusNorm a + logPlusNorm l.sum) := by
      linarith [hadd, hmax]
    rw [hcard, add_mul, one_mul]
    linarith [hstep, ih]

/-- Termwise comparison of mapped list sums. -/
theorem list_sum_le_sum_map {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self)
      (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

/-- Log form of finite-sum-of-products jet splitting: affine in the input
log-bounds (the estimate actually consumed by `raw_growth`). -/
theorem jet_finset_sum_mul_logLe {d : ℕ} {ι : Type*}
    (S : Finset ι) (F G : ι → ComplexSpace d → ℂ)
    (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hF : ∀ p ∈ S, ∀ (u : List (ComplexDerivativeSlot d)) (y : ComplexSpace d),
      y ∈ D → DifferentiableAt ℝ (complexIndependentJet u (F p)) y)
    (hG : ∀ p ∈ S, ∀ (u : List (ComplexDerivativeSlot d)) (y : ComplexSpace d),
      y ∈ D → DifferentiableAt ℝ (complexIndependentJet u (G p)) y)
    (w : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) (hx : x ∈ D) :
    logPlusNorm (complexIndependentJet w (fun y => ∑ p ∈ S, F p y * G p y) x)
      ≤ (S.card : ℝ) * Real.log 2
        + ∑ p ∈ S, (((wordSplits w).length : ℝ) * Real.log 2
          + ((wordSplits w).map fun q =>
            logPlusNorm (complexIndependentJet q.1 (F p) x)
              + logPlusNorm (complexIndependentJet q.2 (G p) x)).sum) := by
  have hsum : ∀ p ∈ S, ∀ (u : List (ComplexDerivativeSlot d)) (y : ComplexSpace d),
      y ∈ D → DifferentiableAt ℝ
        (complexIndependentJet u (fun z => F p z * G p z)) y := by
    intro p hp u y hy
    have hident : ∀ z ∈ D, complexIndependentJet u (fun w => F p w * G p w) z
        = (((wordSplits u).map fun q =>
          complexIndependentJet q.1 (F p) z
          * complexIndependentJet q.2 (G p) z).sum) :=
      fun z hz => complexIndependentJet_mul_all_explicit u (F p) (G p) D hD
        (hF p hp) (hG p hp) z hz
    have hdiff : DifferentiableAt ℝ (fun z => (((wordSplits u).map fun q =>
        complexIndependentJet q.1 (F p) z
        * complexIndependentJet q.2 (G p) z).sum)) y :=
      differentiableAt_list_sum_indexed (wordSplits u) (fun q =>
        (fun z => complexIndependentJet q.1 (F p) z
          * complexIndependentJet q.2 (G p) z)) y (by
        intro a ha
        exact ((hF p hp a.1 y hy).mul (hG p hp a.2 y hy)))
    have hnear : (fun z => complexIndependentJet u (fun w => F p w * G p w) z)
        =ᶠ[𝓝 y] (fun z => (((wordSplits u).map fun q =>
          complexIndependentJet q.1 (F p) z
          * complexIndependentJet q.2 (G p) z).sum)) := by
      filter_upwards [hD.mem_nhds hy] with z hz using hident z hz
    exact hdiff.congr_of_eventuallyEq hnear
  have hident := complexIndependentJet_finsum S
    (fun p y => F p y * G p y) D hD hsum w x hx
  have hterm : ∀ p ∈ S,
      logPlusNorm (complexIndependentJet w (fun y => F p y * G p y) x)
        ≤ ((wordSplits w).length : ℝ) * Real.log 2
          + ((wordSplits w).map fun q =>
            logPlusNorm (complexIndependentJet q.1 (F p) x)
              + logPlusNorm (complexIndependentJet q.2 (G p) x)).sum := by
    intro p hp
    have hexp := complexIndependentJet_mul_all_explicit w (F p) (G p) D hD
      (hF p hp) (hG p hp) x hx
    have hmap : ((((wordSplits w).map fun q =>
        complexIndependentJet q.1 (F p) x * complexIndependentJet q.2 (G p) x).map
        logPlusNorm).sum)
        = (((wordSplits w).map fun q =>
          logPlusNorm (complexIndependentJet q.1 (F p) x
            * complexIndependentJet q.2 (G p) x)).sum) := by
      rw [List.map_map]
      congr 1
    have hlen : ((((wordSplits w).map fun q =>
        complexIndependentJet q.1 (F p) x * complexIndependentJet q.2 (G p) x)).length : ℕ)
        = (wordSplits w).length := List.length_map _
    have hlist := logPlusNorm_listSum_le ((wordSplits w).map fun q =>
      complexIndependentJet q.1 (F p) x * complexIndependentJet q.2 (G p) x)
    rw [hexp]
    rw [hmap, hlen] at hlist
    refine hlist.trans ?_
    exact add_le_add le_rfl (list_sum_le_sum_map _ _ _ (fun q _ =>
      logPlusNorm_mul_le (complexIndependentJet q.1 (F p) x)
        (complexIndependentJet q.2 (G p) x)))
  calc logPlusNorm (complexIndependentJet w (fun y => ∑ p ∈ S, F p y * G p y) x)
        = logPlusNorm
          (∑ p ∈ S, complexIndependentJet w (fun y => F p y * G p y) x) := by
          rw [hident]
      _ ≤ (S.card : ℝ) * Real.log 2
          + ∑ p ∈ S, logPlusNorm
            (complexIndependentJet w (fun y => F p y * G p y) x) :=
          logPlusNorm_sum_le S _
      _ ≤ (S.card : ℝ) * Real.log 2
          + ∑ p ∈ S, (((wordSplits w).length : ℝ) * Real.log 2
            + ((wordSplits w).map fun q =>
              logPlusNorm (complexIndependentJet q.1 (F p) x)
                + logPlusNorm (complexIndependentJet q.2 (G p) x)).sum) := by
          apply add_le_add le_rfl
          exact Finset.sum_le_sum (fun p hp => hterm p hp)

/-- Norm bound for raw-product (fiber-sum) evaluation jets in terms of the
factor evaluation jets (mul-case `raw_growth` input: 04-calculus.tex:295–313). -/
theorem rawProductEvaluation_jet_norm_le
    {A B : RawCoefficientFamily Tag m n k b} (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) (D : Set ℂ)
    (input : ℂ → ComplexSpace (n + k)) (lift : Tag)
    (left : ∀ p : RawProductIndex A B sign d μ,
      LiftedEvaluation (A.raw sign ⟨d, p.val.1⟩) D input)
    (right : ∀ p : RawProductIndex A B sign d μ,
      LiftedEvaluation (B.raw sign ⟨d, p.val.2⟩) D input)
    (hleft : ∀ p, (left p).lift = lift) (hright : ∀ p, (right p).lift = lift)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) (hz : z ∈ D) :
    ‖(rawProductEvaluation A B sign d μ D input lift left right hleft hright).jet w z‖
      ≤ ∑ p : RawProductIndex A B sign d μ,
        (((wordSplits w).map fun q =>
          ‖(left p).jet q.1 z‖ * ‖(right p).jet q.2 z‖).sum) := by
  classical
  set E := rawProductEvaluation A B sign d μ D input lift left right hleft hright with hE
  have hElift : E.lift = lift := rfl
  obtain ⟨W, R, _, hzW, htagR, hrepR⟩ := E.locally_represented z hz
  obtain ⟨hzdom, hjetR⟩ := hrepR z ⟨hzW, hz⟩
  set F : RawProductIndex A B sign d μ → ComplexSpace (n + k) → ℂ :=
    fun p y => (A.raw sign ⟨d, p.val.1⟩).value (R.left p) y with hFdef
  set G : RawProductIndex A B sign d μ → ComplexSpace (n + k) → ℂ :=
    fun p y => (B.raw sign ⟨d, p.val.2⟩).value (R.right p) y with hGdef
  have hval : RawProductRepresentative.value R
      = fun y => ∑ p : RawProductIndex A B sign d μ, F p y * G p y := rfl
  have hRopen : IsOpen R.domain := R.domain_open
  have hzdomR : input z ∈ R.domain := hzdom
  have hRlift : R.lift = E.lift := htagR
  have hFsmooth : ∀ p : RawProductIndex A B sign d μ,
      ContDiffOn ℝ (⊤ : ℕ∞) (F p) R.domain := by
    intro p
    exact (((A.raw sign ⟨d, p.val.1⟩).smooth (R.left p)).mono
      (fun x hx => ((R.mem_domain x).mp hx p).1))
  have hGsmooth : ∀ p : RawProductIndex A B sign d μ,
      ContDiffOn ℝ (⊤ : ℕ∞) (G p) R.domain := by
    intro p
    exact (((B.raw sign ⟨d, p.val.2⟩).smooth (R.right p)).mono
      (fun x hx => ((R.mem_domain x).mp hx p).2))
  have hFdiff : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k)),
      y ∈ R.domain → DifferentiableAt ℝ (complexIndependentJet u (F p)) y :=
    fun p u y hy => smooth_jets_differentiable _ _ hRopen (hFsmooth p) u y hy
  have hGdiff : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k)),
      y ∈ R.domain → DifferentiableAt ℝ (complexIndependentJet u (G p)) y :=
    fun p u y hy => smooth_jets_differentiable _ _ hRopen (hGsmooth p) u y hy
  have hmain := jet_finset_sum_mul_norm
    (Finset.univ : Finset (RawProductIndex A B sign d μ))
    F G R.domain hRopen (fun p _ => hFdiff p) (fun p _ => hGdiff p)
    w (input z) hzdomR
  have hagreeL : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))),
      complexIndependentJet u (F p) (input z) = (left p).jet u z := by
    intro p u
    obtain ⟨WL, rL, _, hzWL, htagL, hrepL⟩ := (left p).locally_represented z hz
    obtain ⟨hzdomL, hjetL⟩ := hrepL z ⟨hzWL, hz⟩
    have hmemL : input z ∈ (A.raw sign ⟨d, p.val.1⟩).domain (R.left p) :=
      ((R.mem_domain (input z)).mp hzdomR p).1
    have e1 : (left p).jet u z
        = complexIndependentJet u ((A.raw sign ⟨d, p.val.1⟩).value rL) (input z) :=
      hjetL u
    have e2 : complexIndependentJet u (F p) (input z)
        = complexIndependentJet u ((A.raw sign ⟨d, p.val.1⟩).value rL) (input z) :=
      representative_jet_eq _ ⟨R.left p, hmemL, (R.left_lift p).trans hRlift⟩
        ⟨rL, hzdomL, htagL.trans ((hleft p).trans hElift.symm)⟩ u
    exact e2.trans e1.symm
  have hagreeR : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))),
      complexIndependentJet u (G p) (input z) = (right p).jet u z := by
    intro p u
    obtain ⟨WR, rR, _, hzWR, htagR', hrepR'⟩ := (right p).locally_represented z hz
    obtain ⟨hzdomR', hjetR'⟩ := hrepR' z ⟨hzWR, hz⟩
    have hmemR : input z ∈ (B.raw sign ⟨d, p.val.2⟩).domain (R.right p) :=
      ((R.mem_domain (input z)).mp hzdomR p).2
    have e1 : (right p).jet u z
        = complexIndependentJet u ((B.raw sign ⟨d, p.val.2⟩).value rR) (input z) :=
      hjetR' u
    have e2 : complexIndependentJet u (G p) (input z)
        = complexIndependentJet u ((B.raw sign ⟨d, p.val.2⟩).value rR) (input z) :=
      representative_jet_eq _ ⟨R.right p, hmemR, (R.right_lift p).trans hRlift⟩
        ⟨rR, hzdomR', htagR'.trans ((hright p).trans hElift.symm)⟩ u
    exact e2.trans e1.symm
  have hLHS : E.jet w z
      = complexIndependentJet w
        (fun y => ∑ p : RawProductIndex A B sign d μ, F p y * G p y) (input z) := by
    have h : E.jet w z
        = complexIndependentJet w (RawProductRepresentative.value R) (input z) :=
      hjetR w
    rw [hval] at h
    exact h
  have hfin : (fun y => ∑ p : RawProductIndex A B sign d μ, F p y * G p y)
      = (fun y => ∑ p ∈ (Finset.univ : Finset (RawProductIndex A B sign d μ)),
        F p y * G p y) := rfl
  rw [hLHS, hfin]
  calc ‖complexIndependentJet w
          (fun y => ∑ p ∈ (Finset.univ : Finset (RawProductIndex A B sign d μ)),
            F p y * G p y) (input z)‖
      ≤ ∑ p ∈ (Finset.univ : Finset (RawProductIndex A B sign d μ)),
        (((wordSplits w).map fun q =>
          ‖complexIndependentJet q.1 (F p) (input z)‖
            * ‖complexIndependentJet q.2 (G p) (input z)‖).sum) := hmain
    _ = ∑ p : RawProductIndex A B sign d μ,
        (((wordSplits w).map fun q =>
          ‖(left p).jet q.1 z‖ * ‖(right p).jet q.2 z‖).sum) := by
        apply Finset.sum_congr rfl
        intro p _
        simp only [hagreeL, hagreeR]

/-- Log bound for raw-product (fiber-sum) evaluation jets in terms of the
factor evaluation jets (affine mul-case input for `raw_growth`). -/
theorem rawProductEvaluation_jet_logLe
    {A B : RawCoefficientFamily Tag m n k b} (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) (D : Set ℂ)
    (input : ℂ → ComplexSpace (n + k)) (lift : Tag)
    (left : ∀ p : RawProductIndex A B sign d μ,
      LiftedEvaluation (A.raw sign ⟨d, p.val.1⟩) D input)
    (right : ∀ p : RawProductIndex A B sign d μ,
      LiftedEvaluation (B.raw sign ⟨d, p.val.2⟩) D input)
    (hleft : ∀ p, (left p).lift = lift) (hright : ∀ p, (right p).lift = lift)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) (hz : z ∈ D) :
    logPlusNorm ((rawProductEvaluation A B sign d μ D input lift left right hleft hright).jet
      w z)
      ≤ ((Finset.univ : Finset (RawProductIndex A B sign d μ)).card : ℝ)
          * Real.log 2
        + ∑ p ∈ (Finset.univ : Finset (RawProductIndex A B sign d μ)),
          (((wordSplits w).length : ℝ) * Real.log 2
            + ((wordSplits w).map fun q =>
              logPlusNorm ((left p).jet q.1 z)
                + logPlusNorm ((right p).jet q.2 z)).sum) := by
  classical
  set E := rawProductEvaluation A B sign d μ D input lift left right hleft hright with hE
  have hElift : E.lift = lift := rfl
  obtain ⟨W, R, _, hzW, htagR, hrepR⟩ := E.locally_represented z hz
  obtain ⟨hzdom, hjetR⟩ := hrepR z ⟨hzW, hz⟩
  set F : RawProductIndex A B sign d μ → ComplexSpace (n + k) → ℂ :=
    fun p y => (A.raw sign ⟨d, p.val.1⟩).value (R.left p) y with hFdef
  set G : RawProductIndex A B sign d μ → ComplexSpace (n + k) → ℂ :=
    fun p y => (B.raw sign ⟨d, p.val.2⟩).value (R.right p) y with hGdef
  have hval : RawProductRepresentative.value R
      = fun y => ∑ p : RawProductIndex A B sign d μ, F p y * G p y := rfl
  have hRopen : IsOpen R.domain := R.domain_open
  have hzdomR : input z ∈ R.domain := hzdom
  have hRlift : R.lift = E.lift := htagR
  have hFsmooth : ∀ p : RawProductIndex A B sign d μ,
      ContDiffOn ℝ (⊤ : ℕ∞) (F p) R.domain := by
    intro p
    exact (((A.raw sign ⟨d, p.val.1⟩).smooth (R.left p)).mono
      (fun x hx => ((R.mem_domain x).mp hx p).1))
  have hGsmooth : ∀ p : RawProductIndex A B sign d μ,
      ContDiffOn ℝ (⊤ : ℕ∞) (G p) R.domain := by
    intro p
    exact (((B.raw sign ⟨d, p.val.2⟩).smooth (R.right p)).mono
      (fun x hx => ((R.mem_domain x).mp hx p).2))
  have hFdiff : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k)),
      y ∈ R.domain → DifferentiableAt ℝ (complexIndependentJet u (F p)) y :=
    fun p u y hy => smooth_jets_differentiable _ _ hRopen (hFsmooth p) u y hy
  have hGdiff : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k)),
      y ∈ R.domain → DifferentiableAt ℝ (complexIndependentJet u (G p)) y :=
    fun p u y hy => smooth_jets_differentiable _ _ hRopen (hGsmooth p) u y hy
  have hmain := jet_finset_sum_mul_logLe
    (Finset.univ : Finset (RawProductIndex A B sign d μ))
    F G R.domain hRopen (fun p _ => hFdiff p) (fun p _ => hGdiff p)
    w (input z) hzdomR
  have hagreeL : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))),
      complexIndependentJet u (F p) (input z) = (left p).jet u z := by
    intro p u
    obtain ⟨WL, rL, _, hzWL, htagL, hrepL⟩ := (left p).locally_represented z hz
    obtain ⟨hzdomL, hjetL⟩ := hrepL z ⟨hzWL, hz⟩
    have hmemL : input z ∈ (A.raw sign ⟨d, p.val.1⟩).domain (R.left p) :=
      ((R.mem_domain (input z)).mp hzdomR p).1
    have e1 : (left p).jet u z
        = complexIndependentJet u ((A.raw sign ⟨d, p.val.1⟩).value rL) (input z) :=
      hjetL u
    have e2 : complexIndependentJet u (F p) (input z)
        = complexIndependentJet u ((A.raw sign ⟨d, p.val.1⟩).value rL) (input z) :=
      representative_jet_eq _ ⟨R.left p, hmemL, (R.left_lift p).trans hRlift⟩
        ⟨rL, hzdomL, htagL.trans ((hleft p).trans hElift.symm)⟩ u
    exact e2.trans e1.symm
  have hagreeR : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))),
      complexIndependentJet u (G p) (input z) = (right p).jet u z := by
    intro p u
    obtain ⟨WR, rR, _, hzWR, htagR', hrepR'⟩ := (right p).locally_represented z hz
    obtain ⟨hzdomR', hjetR'⟩ := hrepR' z ⟨hzWR, hz⟩
    have hmemR : input z ∈ (B.raw sign ⟨d, p.val.2⟩).domain (R.right p) :=
      ((R.mem_domain (input z)).mp hzdomR p).2
    have e1 : (right p).jet u z
        = complexIndependentJet u ((B.raw sign ⟨d, p.val.2⟩).value rR) (input z) :=
      hjetR' u
    have e2 : complexIndependentJet u (G p) (input z)
        = complexIndependentJet u ((B.raw sign ⟨d, p.val.2⟩).value rR) (input z) :=
      representative_jet_eq _ ⟨R.right p, hmemR, (R.right_lift p).trans hRlift⟩
        ⟨rR, hzdomR', htagR'.trans ((hright p).trans hElift.symm)⟩ u
    exact e2.trans e1.symm
  have hLHS : logPlusNorm (E.jet w z)
      = logPlusNorm (complexIndependentJet w
        (fun y => ∑ p : RawProductIndex A B sign d μ, F p y * G p y)
        (input z)) := by
    have h : E.jet w z
        = complexIndependentJet w (RawProductRepresentative.value R) (input z) :=
      hjetR w
    rw [hval] at h
    exact congrArg logPlusNorm h
  have hfin : (fun y => ∑ p : RawProductIndex A B sign d μ, F p y * G p y)
      = (fun y => ∑ p ∈ (Finset.univ : Finset (RawProductIndex A B sign d μ)),
        F p y * G p y) := rfl
  rw [hLHS, hfin]
  refine hmain.trans (add_le_add le_rfl ?_)
  refine Finset.sum_le_sum (fun p _ => le_of_eq ?_)
  simp only [hagreeL, hagreeR]

/-- Bound constants for Q raw jets by recursion on the polynomial
(`raw_growth` assembly: 04-calculus.tex:245–313). -/
def polyRawJetBound (Bin Nf Ns : ℝ) : PacketPolynomial s → ℝ
  | .constant c => max 1 ‖c‖
  | .input _ => Bin
  | .add f g => polyRawJetBound Bin Nf Ns f + polyRawJetBound Bin Nf Ns g
  | .mul f g => Nf * Ns * polyRawJetBound Bin Nf Ns f * polyRawJetBound Bin Nf Ns g

theorem polyRawJetBound_nonneg (Bin Nf Ns : ℝ)
    (hBin : 0 ≤ Bin) (hNf : 0 ≤ Nf) (hNs : 0 ≤ Ns) :
    ∀ p : PacketPolynomial s, 0 ≤ polyRawJetBound Bin Nf Ns p := by
  intro p
  induction p with
  | constant c =>
    simp only [polyRawJetBound]
    exact le_trans zero_le_one (le_max_left 1 ‖c‖)
  | input _ =>
    simp only [polyRawJetBound]
    exact hBin
  | add f g ihf ihg =>
    simp only [polyRawJetBound]
    exact add_nonneg ihf ihg
  | mul f g ihf ihg =>
    simp only [polyRawJetBound]
    exact mul_nonneg (mul_nonneg (mul_nonneg hNf hNs) ihf) ihg

/-- Q raw jets obey the recursive bound under uniform input-jet bounds and
a uniform fiber-card bound (all four polynomial cases; the mul case is the
fiber-sum bound above; Leibniz subwords stay within the word-length cap). -/
theorem polyRawFamily_jet_norm_bound
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E_domain : Fin s → Bool → PacketLabel m → Set ℂ)
    (E : ∀ j sign' α', LiftedEvaluation ((A.core j).raw sign' α')
      (E_domain j sign' α') T.input)
    (L : Tag) (hL : ∀ j sign' α', (E j sign' α').lift = L)
    (Bin Nf : ℝ) (K : ℕ) (hBin0 : 0 ≤ Bin) (hNf0 : 0 ≤ Nf)
    (hBin : ∀ (j : Fin s) (sign' : Bool) (α' : PacketLabel m)
      (u : List (ComplexDerivativeSlot (n + k))) (z : ℂ),
      ‖(E j sign' α').jet u z‖ ≤ Bin)
    (hFiber : ∀ (A' B' : RawCoefficientFamily Tag m n k b) (sign : Bool)
      (d : Fin (m + 1)) (μ : Space d.val),
      ((rawProductFiberFinset A' B' sign d μ).card : ℝ) ≤ Nf)
    (p : PacketPolynomial s) :
    ∀ (sign : Bool) (α : PacketLabel m) (w : List (ComplexDerivativeSlot (n + k))),
    w.length ≤ K → ∀ z : ℂ, z ∈ qEvalDomain E_domain →
    ‖(polyRawFamily_evalAux p E_domain E L hL sign α).1.jet w z‖
      ≤ polyRawJetBound Bin Nf ((2 ^ K : ℕ) : ℝ) p := by
  induction p with
  | constant c =>
    intro sign α w hw z _
    have hjet : (polyRawFamily_evalAux (PacketPolynomial.constant c)
        E_domain E L hL sign α).1.jet w z
        = (if w = [] then (if α.2 = 0 then c else 0) else 0) := rfl
    rw [hjet]
    simp only [polyRawJetBound]
    by_cases hnil : w = []
    · subst hnil
      simp only [ite_true]
      by_cases hα : α.2 = 0
      · have hc : (if α.2 = 0 then c else (0 : ℂ)) = c := by simp [hα]
        rw [hc]
        exact le_max_right 1 ‖c‖
      · have h0 : (if α.2 = 0 then c else (0 : ℂ)) = 0 := by simp [hα]
        rw [h0]
        simp only [norm_zero]
        exact le_trans zero_le_one (le_max_left 1 ‖c‖)
    · have h0 : (if w = [] then (if α.2 = 0 then c else (0 : ℂ)) else (0 : ℂ))
          = 0 := by simp [hnil]
      rw [h0]
      simp only [norm_zero]
      exact le_trans zero_le_one (le_max_left 1 ‖c‖)
  | input i =>
    intro sign α w hw z _
    have hjet : (polyRawFamily_evalAux (PacketPolynomial.input i)
        E_domain E L hL sign α).1.jet w z = (E i sign α).jet w z := rfl
    rw [hjet]
    simp only [polyRawJetBound]
    exact hBin i sign α w z
  | add f g ihf ihg =>
    intro sign α w hw z hzD
    have hadd : (polyRawFamily_evalAux (PacketPolynomial.add f g)
        E_domain E L hL sign α).1.jet w z
        = (polyRawFamily_evalAux f E_domain E L hL sign α).1.jet w z
          + (polyRawFamily_evalAux g E_domain E L hL sign α).1.jet w z := rfl
    rw [hadd]
    simp only [polyRawJetBound]
    exact (norm_add_le _ _).trans
      (add_le_add (ihf sign α w hw z hzD) (ihg sign α w hw z hzD))
  | mul f g ihf ihg =>
    intro sign α w hw z hzD
    have hmul : (polyRawFamily_evalAux (PacketPolynomial.mul f g)
        E_domain E L hL sign α).1.jet w z
        = (rawProductEvaluation (polyRawFamily A f) (polyRawFamily A g)
          sign α.1 α.2 (qEvalDomain E_domain) T.input L
          (fun fib => (polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1)
          (fun fib => (polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1)
          (fun fib => (polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).2)
          (fun fib => (polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).2)).jet
          w z := rfl
    have hle := rawProductEvaluation_jet_norm_le (A := polyRawFamily A f)
      (B := polyRawFamily A g) sign α.1 α.2
      (qEvalDomain E_domain) T.input L
      (fun fib => (polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1)
      (fun fib => (polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1)
      (fun fib => (polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).2)
      (fun fib => (polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).2)
      w z hzD
    have hBf := polyRawJetBound_nonneg Bin Nf ((2 ^ K : ℕ) : ℝ)
      hBin0 hNf0 (Nat.cast_nonneg _) f
    have hBg := polyRawJetBound_nonneg Bin Nf ((2 ^ K : ℕ) : ℝ)
      hBin0 hNf0 (Nat.cast_nonneg _) g
    have hsub : ∀ (fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
          sign α.1 α.2) (qp : List (ComplexDerivativeSlot (n + k)) ×
          List (ComplexDerivativeSlot (n + k))),
        qp ∈ wordSplits w →
        ‖(polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
            qp.1 z‖
          * ‖(polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
            qp.2 z‖
          ≤ polyRawJetBound Bin Nf ((2 ^ K : ℕ) : ℝ) f
            * polyRawJetBound Bin Nf ((2 ^ K : ℕ) : ℝ) g := by
      intro fib qp hq
      have hlen := wordSplits_length w qp hq
      have h1 : qp.1.length ≤ K := by omega
      have h2 : qp.2.length ≤ K := by omega
      exact mul_le_mul (ihf _ _ _ h1 z hzD) (ihg _ _ _ h2 z hzD) (norm_nonneg _) hBf
    have hinner : ∀ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
        sign α.1 α.2,
        (((wordSplits w).map fun qp =>
          ‖(polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
            qp.1 z‖
            * ‖(polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
              qp.2 z‖).sum)
        ≤ ((2 ^ K : ℕ) : ℝ)
          * (polyRawJetBound Bin Nf ((2 ^ K : ℕ) : ℝ) f
            * polyRawJetBound Bin Nf ((2 ^ K : ℕ) : ℝ) g) := by
      intro fib
      have hsum := list_sum_le_length_mul _ _
        (fun b hb => by
          obtain ⟨qp, hq, rfl⟩ := List.mem_map.mp hb
          exact hsub fib qp hq)
      have hcard : ((((wordSplits w).map fun qp =>
          ‖(polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
            qp.1 z‖
            * ‖(polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
              qp.2 z‖).length : ℕ) : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by
        rw [List.length_map, wordSplits_card]
        exact Nat.cast_le.mpr (pow_le_pow_right₀ one_le_two hw)
      exact hsum.trans
        (mul_le_mul_of_nonneg_right hcard (mul_nonneg hBf hBg))
    have houter : ∑ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
          sign α.1 α.2,
          (((wordSplits w).map fun qp =>
            ‖(polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
              qp.1 z‖
              * ‖(polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
                qp.2 z‖).sum)
        ≤ ((rawProductFiberFinset (polyRawFamily A f) (polyRawFamily A g)
            sign α.1 α.2).card : ℝ)
          * (((2 ^ K : ℕ) : ℝ)
            * (polyRawJetBound Bin Nf ((2 ^ K : ℕ) : ℝ) f
              * polyRawJetBound Bin Nf ((2 ^ K : ℕ) : ℝ) g)) := by
      have h2 := Finset.sum_le_sum
        (fun fib (_ : fib ∈ (Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
          (polyRawFamily A g) sign α.1 α.2))) => hinner fib)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at h2
      exact h2
    rw [hmul]
    simp only [polyRawJetBound]
    exact hle.trans (houter.trans (by
      have hfib := hFiber (polyRawFamily A f) (polyRawFamily A g) sign α.1 α.2
      have hC0 : 0 ≤ ((2 ^ K : ℕ) : ℝ)
          * (polyRawJetBound Bin Nf ((2 ^ K : ℕ) : ℝ) f
            * polyRawJetBound Bin Nf ((2 ^ K : ℕ) : ℝ) g) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hBf hBg)
      have hmul2 := mul_le_mul_of_nonneg_right hfib hC0
      linear_combination hmul2))

/-- Log-bound constants for Q raw jets by recursion (affine `raw_growth`
assembly: 04-calculus.tex:245–313). -/
def polyRawLogBound (Blin Nf Ns : ℝ) : PacketPolynomial s → ℝ
  | .constant c => logPlusNorm c
  | .input _ => Blin
  | .add f g => Real.log 2 + polyRawLogBound Blin Nf Ns f
      + polyRawLogBound Blin Nf Ns g
  | .mul f g => Nf * Real.log 2
      + Nf * (Ns * Real.log 2
        + Ns * (polyRawLogBound Blin Nf Ns f + polyRawLogBound Blin Nf Ns g))

theorem polyRawLogBound_nonneg (Blin Nf Ns : ℝ)
    (hBin : 0 ≤ Blin) (hNf : 0 ≤ Nf) (hNs : 0 ≤ Ns) :
    ∀ p : PacketPolynomial s, 0 ≤ polyRawLogBound Blin Nf Ns p := by
  intro p
  induction p with
  | constant c =>
    simp only [polyRawLogBound]
    exact logPlusNorm_nonneg c
  | input _ =>
    simp only [polyRawLogBound]
    exact hBin
  | add f g ihf ihg =>
    simp only [polyRawLogBound]
    exact add_nonneg (add_nonneg real_log_two_nonneg ihf) ihg
  | mul f g ihf ihg =>
    simp only [polyRawLogBound]
    exact add_nonneg (mul_nonneg hNf real_log_two_nonneg)
      (mul_nonneg hNf (add_nonneg (mul_nonneg hNs real_log_two_nonneg)
        (mul_nonneg hNs (add_nonneg ihf ihg))))

/-- Q raw log-jets obey the recursive bound under uniform input log-bounds
and a uniform fiber-card bound (all four polynomial cases; the mul case is
the fiber-sum log bound above). -/
theorem polyRawFamily_jet_logLe
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E_domain : Fin s → Bool → PacketLabel m → Set ℂ)
    (E : ∀ j sign' α', LiftedEvaluation ((A.core j).raw sign' α')
      (E_domain j sign' α') T.input)
    (L : Tag) (hL : ∀ j sign' α', (E j sign' α').lift = L)
    (Blin Nf : ℝ) (K : ℕ) (hBin0 : 0 ≤ Blin) (hNf0 : 0 ≤ Nf)
    (hBin : ∀ (j : Fin s) (sign' : Bool) (α' : PacketLabel m)
      (u : List (ComplexDerivativeSlot (n + k))) (z : ℂ),
      logPlusNorm ((E j sign' α').jet u z) ≤ Blin)
    (hFiber : ∀ (A' B' : RawCoefficientFamily Tag m n k b) (sign : Bool)
      (d : Fin (m + 1)) (μ : Space d.val),
      ((rawProductFiberFinset A' B' sign d μ).card : ℝ) ≤ Nf)
    (p : PacketPolynomial s) :
    ∀ (sign : Bool) (α : PacketLabel m) (w : List (ComplexDerivativeSlot (n + k))),
    w.length ≤ K → ∀ z : ℂ, z ∈ qEvalDomain E_domain →
    logPlusNorm ((polyRawFamily_evalAux p E_domain E L hL sign α).1.jet w z)
      ≤ polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) p := by
  induction p with
  | constant c =>
    intro sign α w hw z _
    have hjet : (polyRawFamily_evalAux (PacketPolynomial.constant c)
        E_domain E L hL sign α).1.jet w z
        = (if w = [] then (if α.2 = 0 then c else 0) else 0) := rfl
    have hz : logPlusNorm (0 : ℂ) = 0 := by
      simp only [logPlusNorm, norm_zero, max_eq_left zero_le_one, Real.log_one]
    rw [hjet]
    simp only [polyRawLogBound]
    by_cases hnil : w = []
    · subst hnil
      simp only [ite_true]
      by_cases hα : α.2 = 0
      · have hc : (if α.2 = 0 then c else (0 : ℂ)) = c := by simp [hα]
        rw [hc]
      · have h0 : (if α.2 = 0 then c else (0 : ℂ)) = 0 := by simp [hα]
        rw [h0, hz]
        exact logPlusNorm_nonneg c
    · have h0 : (if w = [] then (if α.2 = 0 then c else (0 : ℂ)) else (0 : ℂ))
          = 0 := by simp [hnil]
      rw [h0, hz]
      exact logPlusNorm_nonneg c
  | input i =>
    intro sign α w hw z _
    have hjet : (polyRawFamily_evalAux (PacketPolynomial.input i)
        E_domain E L hL sign α).1.jet w z = (E i sign α).jet w z := rfl
    rw [hjet]
    simp only [polyRawLogBound]
    exact hBin i sign α w z
  | add f g ihf ihg =>
    intro sign α w hw z hzD
    have hadd : (polyRawFamily_evalAux (PacketPolynomial.add f g)
        E_domain E L hL sign α).1.jet w z
        = (polyRawFamily_evalAux f E_domain E L hL sign α).1.jet w z
          + (polyRawFamily_evalAux g E_domain E L hL sign α).1.jet w z := rfl
    have hBf := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ)
      hBin0 hNf0 (Nat.cast_nonneg _) f
    have hBg := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ)
      hBin0 hNf0 (Nat.cast_nonneg _) g
    have h2 := logPlusNorm_add_le
      ((polyRawFamily_evalAux f E_domain E L hL sign α).1.jet w z)
      ((polyRawFamily_evalAux g E_domain E L hL sign α).1.jet w z)
    have hmax : max
          (logPlusNorm ((polyRawFamily_evalAux f E_domain E L hL sign α).1.jet w z))
          (logPlusNorm
            ((polyRawFamily_evalAux g E_domain E L hL sign α).1.jet w z))
        ≤ polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
          + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g := by
      rcases le_total
        (logPlusNorm ((polyRawFamily_evalAux f E_domain E L hL sign α).1.jet w z))
        (logPlusNorm
          ((polyRawFamily_evalAux g E_domain E L hL sign α).1.jet w z)) with
        hle | hle
      · rw [max_eq_right hle]
        linarith [ihg sign α w hw z hzD, hBf]
      · rw [max_eq_left hle]
        linarith [ihf sign α w hw z hzD, hBg]
    rw [hadd]
    simp only [polyRawLogBound]
    exact h2.trans (by linarith [hmax])
  | mul f g ihf ihg =>
    intro sign α w hw z hzD
    have hmul : (polyRawFamily_evalAux (PacketPolynomial.mul f g)
        E_domain E L hL sign α).1.jet w z
        = (rawProductEvaluation (polyRawFamily A f) (polyRawFamily A g)
          sign α.1 α.2 (qEvalDomain E_domain) T.input L
          (fun fib => (polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1)
          (fun fib => (polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1)
          (fun fib => (polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).2)
          (fun fib => (polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).2)).jet
          w z := rfl
    have hle := rawProductEvaluation_jet_logLe (A := polyRawFamily A f)
      (B := polyRawFamily A g) sign α.1 α.2
      (qEvalDomain E_domain) T.input L
      (fun fib => (polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1)
      (fun fib => (polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1)
      (fun fib => (polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).2)
      (fun fib => (polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).2)
      w z hzD
    have hNs0 : (0 : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := Nat.cast_nonneg _
    have hBf := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ)
      hBin0 hNf0 hNs0 f
    have hBg := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ)
      hBin0 hNf0 hNs0 g
    have hsub : ∀ (fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
          sign α.1 α.2) (qp : List (ComplexDerivativeSlot (n + k)) ×
          List (ComplexDerivativeSlot (n + k))),
        qp ∈ wordSplits w →
        logPlusNorm
            ((polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
              qp.1 z)
          + logPlusNorm
            ((polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
              qp.2 z)
          ≤ polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
            + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g := by
      intro fib qp hq
      have hlen := wordSplits_length w qp hq
      have h1 : qp.1.length ≤ K := by omega
      have h2 : qp.2.length ≤ K := by omega
      exact add_le_add (ihf _ _ _ h1 z hzD) (ihg _ _ _ h2 z hzD)
    have hlenW : (((wordSplits w).length : ℕ) : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by
      rw [wordSplits_card]
      exact Nat.cast_le.mpr (pow_le_pow_right₀ one_le_two hw)
    have hinner : ∀ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
        sign α.1 α.2,
        ((wordSplits w).length : ℝ) * Real.log 2
          + ((wordSplits w).map fun qp =>
            logPlusNorm
              ((polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
                qp.1 z)
              + logPlusNorm
                ((polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
                  qp.2 z)).sum
        ≤ ((2 ^ K : ℕ) : ℝ) * Real.log 2
          + ((2 ^ K : ℕ) : ℝ)
            * (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
              + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g) := by
      intro fib
      have hlenEq : ((((wordSplits w).map fun qp =>
          logPlusNorm
            ((polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
              qp.1 z)
            + logPlusNorm
              ((polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
                qp.2 z)).length : ℕ) : ℝ)
          = (((wordSplits w).length : ℕ) : ℝ) := by
        rw [List.length_map]
      have hsum := list_sum_le_length_mul _ _
        (fun b hb => by
          obtain ⟨qp, hq, rfl⟩ := List.mem_map.mp hb
          exact hsub fib qp hq)
      rw [hlenEq] at hsum
      have hsplit : ((wordSplits w).length : ℝ) * Real.log 2
          ≤ ((2 ^ K : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hlenW real_log_two_nonneg
      have hmap : ((wordSplits w).map fun qp =>
            logPlusNorm
              ((polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
                qp.1 z)
              + logPlusNorm
                ((polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
                  qp.2 z)).sum
          ≤ ((2 ^ K : ℕ) : ℝ)
            * (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
              + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g) :=
        hsum.trans (mul_le_mul_of_nonneg_right hlenW (add_nonneg hBf hBg))
      exact add_le_add hsplit hmap
    have houter : ∑ fib ∈ (Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
          (polyRawFamily A g) sign α.1 α.2)),
          (((wordSplits w).length : ℝ) * Real.log 2
            + ((wordSplits w).map fun qp =>
              logPlusNorm
                ((polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
                  qp.1 z)
                + logPlusNorm
                  ((polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
                    qp.2 z)).sum)
        ≤ ((Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
            (polyRawFamily A g) sign α.1 α.2)).card : ℝ)
          * (((2 ^ K : ℕ) : ℝ) * Real.log 2
            + ((2 ^ K : ℕ) : ℝ)
              * (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
                + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g)) := by
      have h2 := Finset.sum_le_sum
        (fun fib (_ : fib ∈ (Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
          (polyRawFamily A g) sign α.1 α.2))) => hinner fib)
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      exact h2
    have hfib := hFiber (polyRawFamily A f) (polyRawFamily A g) sign α.1 α.2
    have hcardU : (((Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign α.1 α.2)).card : ℕ) : ℝ) ≤ Nf := by
      rw [Finset.card_univ, Fintype.card_coe]
      exact hfib
    have hC0 : 0 ≤ ((2 ^ K : ℕ) : ℝ) * Real.log 2
        + ((2 ^ K : ℕ) : ℝ)
          * (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
            + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g) :=
      add_nonneg (mul_nonneg hNs0 real_log_two_nonneg)
        (mul_nonneg hNs0 (add_nonneg hBf hBg))
    have hlead : ((Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign α.1 α.2)).card : ℝ) * Real.log 2
        ≤ Nf * Real.log 2 :=
      mul_le_mul_of_nonneg_right hcardU real_log_two_nonneg
    have hrest : ∑ fib ∈ (Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign α.1 α.2)),
          (((wordSplits w).length : ℝ) * Real.log 2
            + ((wordSplits w).map fun qp =>
              logPlusNorm
                ((polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
                  qp.1 z)
                + logPlusNorm
                  ((polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
                    qp.2 z)).sum)
        ≤ Nf * (((2 ^ K : ℕ) : ℝ) * Real.log 2
          + ((2 ^ K : ℕ) : ℝ)
            * (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
              + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g)) :=
      houter.trans (mul_le_mul_of_nonneg_right hcardU hC0)
    rw [hmul]
    simp only [polyRawLogBound]
    exact hle.trans (add_le_add hlead hrest)

theorem polyRawLogBound_affine (Blin A₁ A₀ Nf Ns S : ℝ)
    (hNf0 : 0 ≤ Nf) (hNs0 : 0 ≤ Ns) (hBin : Blin ≤ A₁ * S + A₀)
    (p : PacketPolynomial s) :
    polyRawLogBound Blin Nf Ns p
      ≤ polyRawLogCoeff₁ A₁ Nf Ns p * S + polyRawLogCoeff₀ A₁ A₀ Nf Ns p := by
  induction p with
  | constant c =>
    simpa only [polyRawLogBound, polyRawLogCoeff₁, polyRawLogCoeff₀,
      zero_mul, zero_add] using le_rfl
  | input _ =>
    simpa only [polyRawLogBound, polyRawLogCoeff₁, polyRawLogCoeff₀] using hBin
  | add f g ihf ihg =>
    simp only [polyRawLogBound, polyRawLogCoeff₁, polyRawLogCoeff₀]
    linarith [ihf, ihg]
  | mul f g ihf ihg =>
    simp only [polyRawLogBound, polyRawLogCoeff₁, polyRawLogCoeff₀]
    nlinarith [mul_nonneg hNf0 hNs0, ihf, ihg]

/-- Combined input-log bound from per-input affine bounds: with nonnegative
`S`, every `B j ≤ a j * S + b j` is majorized by the summed absolute
affine bound (no nonempty-family/max needed, uniform in `s`). -/
theorem polyInputLogBound_combine {s : ℕ} (a b : Fin s → ℝ) (S : ℝ)
    (hS : 0 ≤ S) (B : Fin s → ℝ) (hB : ∀ j, B j ≤ a j * S + b j) :
    ∀ j, B j ≤ (∑ k, |a k|) * S + ∑ k, |b k| := by
  intro j
  apply (hB j).trans
  have ha : a j * S ≤ (∑ k, |a k|) * S := by
    have h1 : a j * S ≤ |a j| * S :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hS
    have h2 : |a j| * S ≤ (∑ k, |a k|) * S :=
      mul_le_mul_of_nonneg_right
        (Finset.single_le_sum
          (fun k (_ : k ∈ (Finset.univ : Finset (Fin s))) => abs_nonneg (a k))
          (Finset.mem_univ j)) hS
    exact h1.trans h2
  have hb : b j ≤ ∑ k, |b k| := by
    exact (le_abs_self _).trans
      (Finset.single_le_sum
        (fun k (_ : k ∈ (Finset.univ : Finset (Fin s))) => abs_nonneg (b k))
        (Finset.mem_univ j))
  linarith [ha, hb]

/-- Q raw log-jets at a fixed point under pointwise input bounds (variant
of the uniform induction for per-point growth data). -/
theorem polyRawFamily_jet_logLe_at
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E_domain : Fin s → Bool → PacketLabel m → Set ℂ)
    (E : ∀ j sign' α', LiftedEvaluation ((A.core j).raw sign' α')
      (E_domain j sign' α') T.input)
    (L : Tag) (hL : ∀ j sign' α', (E j sign' α').lift = L)
    (Blin Nf : ℝ) (K : ℕ) (hBin0 : 0 ≤ Blin) (hNf0 : 0 ≤ Nf)
    (hFiber : ∀ (A' B' : RawCoefficientFamily Tag m n k b) (sign : Bool)
      (d : Fin (m + 1)) (μ : Space d.val),
      ((rawProductFiberFinset A' B' sign d μ).card : ℝ) ≤ Nf)
    (z : ℂ) (hz : z ∈ qEvalDomain E_domain)
    (hBin : ∀ (j : Fin s) (sign' : Bool) (α' : PacketLabel m)
      (u : List (ComplexDerivativeSlot (n + k))),
      logPlusNorm ((E j sign' α').jet u z) ≤ Blin)
    (p : PacketPolynomial s) :
    ∀ (sign : Bool) (α : PacketLabel m) (w : List (ComplexDerivativeSlot (n + k))),
    w.length ≤ K →
    logPlusNorm ((polyRawFamily_evalAux p E_domain E L hL sign α).1.jet w z)
      ≤ polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) p := by
  induction p with
  | constant c =>
    intro sign α w hw
    have hjet : (polyRawFamily_evalAux (PacketPolynomial.constant c)
        E_domain E L hL sign α).1.jet w z
        = (if w = [] then (if α.2 = 0 then c else 0) else 0) := rfl
    have hz0 : logPlusNorm (0 : ℂ) = 0 := by
      simp only [logPlusNorm, norm_zero, max_eq_left zero_le_one, Real.log_one]
    rw [hjet]
    simp only [polyRawLogBound]
    by_cases hnil : w = []
    · subst hnil
      simp only [ite_true]
      by_cases hα : α.2 = 0
      · have hc : (if α.2 = 0 then c else (0 : ℂ)) = c := by simp [hα]
        rw [hc]
      · have h0 : (if α.2 = 0 then c else (0 : ℂ)) = 0 := by simp [hα]
        rw [h0, hz0]
        exact logPlusNorm_nonneg c
    · have h0 : (if w = [] then (if α.2 = 0 then c else (0 : ℂ)) else (0 : ℂ))
          = 0 := by simp [hnil]
      rw [h0, hz0]
      exact logPlusNorm_nonneg c
  | input i =>
    intro sign α w hw
    have hjet : (polyRawFamily_evalAux (PacketPolynomial.input i)
        E_domain E L hL sign α).1.jet w z = (E i sign α).jet w z := rfl
    rw [hjet]
    simp only [polyRawLogBound]
    exact hBin i sign α w
  | add f g ihf ihg =>
    intro sign α w hw
    have hadd : (polyRawFamily_evalAux (PacketPolynomial.add f g)
        E_domain E L hL sign α).1.jet w z
        = (polyRawFamily_evalAux f E_domain E L hL sign α).1.jet w z
          + (polyRawFamily_evalAux g E_domain E L hL sign α).1.jet w z := rfl
    have hBf := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ)
      hBin0 hNf0 (Nat.cast_nonneg _) f
    have hBg := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ)
      hBin0 hNf0 (Nat.cast_nonneg _) g
    have h2 := logPlusNorm_add_le
      ((polyRawFamily_evalAux f E_domain E L hL sign α).1.jet w z)
      ((polyRawFamily_evalAux g E_domain E L hL sign α).1.jet w z)
    have hmax : max
          (logPlusNorm ((polyRawFamily_evalAux f E_domain E L hL sign α).1.jet w z))
          (logPlusNorm
            ((polyRawFamily_evalAux g E_domain E L hL sign α).1.jet w z))
        ≤ polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
          + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g := by
      rcases le_total
        (logPlusNorm ((polyRawFamily_evalAux f E_domain E L hL sign α).1.jet w z))
        (logPlusNorm
          ((polyRawFamily_evalAux g E_domain E L hL sign α).1.jet w z)) with
        hle | hle
      · rw [max_eq_right hle]
        linarith [ihg sign α w hw, hBf]
      · rw [max_eq_left hle]
        linarith [ihf sign α w hw, hBg]
    rw [hadd]
    simp only [polyRawLogBound]
    exact h2.trans (by linarith [hmax])
  | mul f g ihf ihg =>
    intro sign α w hw
    have hmul : (polyRawFamily_evalAux (PacketPolynomial.mul f g)
        E_domain E L hL sign α).1.jet w z
        = (rawProductEvaluation (polyRawFamily A f) (polyRawFamily A g)
          sign α.1 α.2 (qEvalDomain E_domain) T.input L
          (fun fib => (polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1)
          (fun fib => (polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1)
          (fun fib => (polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).2)
          (fun fib => (polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).2)).jet
          w z := rfl
    have hle := rawProductEvaluation_jet_logLe (A := polyRawFamily A f)
      (B := polyRawFamily A g) sign α.1 α.2
      (qEvalDomain E_domain) T.input L
      (fun fib => (polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1)
      (fun fib => (polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1)
      (fun fib => (polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).2)
      (fun fib => (polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).2)
      w z hz
    have hNs0 : (0 : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := Nat.cast_nonneg _
    have hBf := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ)
      hBin0 hNf0 hNs0 f
    have hBg := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ)
      hBin0 hNf0 hNs0 g
    have hsub : ∀ (fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
          sign α.1 α.2) (qp : List (ComplexDerivativeSlot (n + k)) ×
          List (ComplexDerivativeSlot (n + k))),
        qp ∈ wordSplits w →
        logPlusNorm
            ((polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
              qp.1 z)
          + logPlusNorm
            ((polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
              qp.2 z)
          ≤ polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
            + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g := by
      intro fib qp hq
      have hlen := wordSplits_length w qp hq
      have h1 : qp.1.length ≤ K := by omega
      have h2 : qp.2.length ≤ K := by omega
      exact add_le_add (ihf _ _ _ h1) (ihg _ _ _ h2)
    have hlenW : (((wordSplits w).length : ℕ) : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by
      rw [wordSplits_card]
      exact Nat.cast_le.mpr (pow_le_pow_right₀ one_le_two hw)
    have hinner : ∀ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
        sign α.1 α.2,
        ((wordSplits w).length : ℝ) * Real.log 2
          + ((wordSplits w).map fun qp =>
            logPlusNorm
              ((polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
                qp.1 z)
              + logPlusNorm
                ((polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
                  qp.2 z)).sum
        ≤ ((2 ^ K : ℕ) : ℝ) * Real.log 2
          + ((2 ^ K : ℕ) : ℝ)
            * (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
              + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g) := by
      intro fib
      have hlenEq : ((((wordSplits w).map fun qp =>
          logPlusNorm
            ((polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
              qp.1 z)
            + logPlusNorm
              ((polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
                qp.2 z)).length : ℕ) : ℝ)
          = (((wordSplits w).length : ℕ) : ℝ) := by
        rw [List.length_map]
      have hsum := list_sum_le_length_mul _ _
        (fun b hb => by
          obtain ⟨qp, hq, rfl⟩ := List.mem_map.mp hb
          exact hsub fib qp hq)
      rw [hlenEq] at hsum
      have hsplit : ((wordSplits w).length : ℝ) * Real.log 2
          ≤ ((2 ^ K : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hlenW real_log_two_nonneg
      have hmap : ((wordSplits w).map fun qp =>
            logPlusNorm
              ((polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
                qp.1 z)
              + logPlusNorm
                ((polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
                  qp.2 z)).sum
          ≤ ((2 ^ K : ℕ) : ℝ)
            * (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
              + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g) :=
        hsum.trans (mul_le_mul_of_nonneg_right hlenW (add_nonneg hBf hBg))
      exact add_le_add hsplit hmap
    have houter : ∑ fib ∈ (Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
          (polyRawFamily A g) sign α.1 α.2)),
          (((wordSplits w).length : ℝ) * Real.log 2
            + ((wordSplits w).map fun qp =>
              logPlusNorm
                ((polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
                  qp.1 z)
                + logPlusNorm
                  ((polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
                    qp.2 z)).sum)
        ≤ ((Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
            (polyRawFamily A g) sign α.1 α.2)).card : ℝ)
          * (((2 ^ K : ℕ) : ℝ) * Real.log 2
            + ((2 ^ K : ℕ) : ℝ)
              * (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
                + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g)) := by
      have h2 := Finset.sum_le_sum
        (fun fib (_ : fib ∈ (Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
          (polyRawFamily A g) sign α.1 α.2))) => hinner fib)
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      exact h2
    have hfib := hFiber (polyRawFamily A f) (polyRawFamily A g) sign α.1 α.2
    have hcardU : (((Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign α.1 α.2)).card : ℕ) : ℝ) ≤ Nf := by
      rw [Finset.card_univ, Fintype.card_coe]
      exact hfib
    have hC0 : 0 ≤ ((2 ^ K : ℕ) : ℝ) * Real.log 2
        + ((2 ^ K : ℕ) : ℝ)
          * (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
          + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g) :=
      add_nonneg (mul_nonneg hNs0 real_log_two_nonneg)
        (mul_nonneg hNs0 (add_nonneg hBf hBg))
    have hlead : ((Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign α.1 α.2)).card : ℝ) * Real.log 2
        ≤ Nf * Real.log 2 :=
      mul_le_mul_of_nonneg_right hcardU real_log_two_nonneg
    have hrest : ∑ fib ∈ (Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign α.1 α.2)),
          (((wordSplits w).length : ℝ) * Real.log 2
            + ((wordSplits w).map fun qp =>
              logPlusNorm
                ((polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
                  qp.1 z)
                + logPlusNorm
                  ((polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
                    qp.2 z)).sum)
        ≤ Nf * (((2 ^ K : ℕ) : ℝ) * Real.log 2
          + ((2 ^ K : ℕ) : ℝ)
            * (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
              + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g)) :=
      houter.trans (mul_le_mul_of_nonneg_right hcardU hC0)
    rw [hmul]
    simp only [polyRawLogBound]
    exact hle.trans (add_le_add hlead hrest)

/-- Q raw log-jets with sublist-scoped input bounds: only subwords of the
queried word need input data (Leibniz subwords stay inside by
`wordSplits_sublist`, so derivative scope hypotheses suffice). -/
theorem polyRawFamily_jet_logLe_scoped
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E_domain : Fin s → Bool → PacketLabel m → Set ℂ)
    (E : ∀ j sign' α', LiftedEvaluation ((A.core j).raw sign' α')
      (E_domain j sign' α') T.input)
    (L : Tag) (hL : ∀ j sign' α', (E j sign' α').lift = L)
    (Blin Nf : ℝ) (K : ℕ) (hBin0 : 0 ≤ Blin) (hNf0 : 0 ≤ Nf)
    (hFiber : ∀ (A' B' : RawCoefficientFamily Tag m n k b) (sign : Bool)
      (d : Fin (m + 1)) (μ : Space d.val),
      ((rawProductFiberFinset A' B' sign d μ).card : ℝ) ≤ Nf)
    (z : ℂ) (hz : z ∈ qEvalDomain E_domain)
    (W : List (ComplexDerivativeSlot (n + k)))
    (hBin : ∀ (j : Fin s) (sign' : Bool) (α' : PacketLabel m)
      (u : List (ComplexDerivativeSlot (n + k))),
      u.Sublist W → logPlusNorm ((E j sign' α').jet u z) ≤ Blin)
    (p : PacketPolynomial s) :
    ∀ (sign : Bool) (α : PacketLabel m) (w : List (ComplexDerivativeSlot (n + k))),
    w.Sublist W → w.length ≤ K →
    logPlusNorm ((polyRawFamily_evalAux p E_domain E L hL sign α).1.jet w z)
      ≤ polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) p := by
  induction p with
  | constant c =>
    intro sign α w _hsubW hw
    have hjet : (polyRawFamily_evalAux (PacketPolynomial.constant c)
        E_domain E L hL sign α).1.jet w z
        = (if w = [] then (if α.2 = 0 then c else 0) else 0) := rfl
    have hz0 : logPlusNorm (0 : ℂ) = 0 := by
      simp only [logPlusNorm, norm_zero, max_eq_left zero_le_one, Real.log_one]
    rw [hjet]
    simp only [polyRawLogBound]
    by_cases hnil : w = []
    · subst hnil
      simp only [ite_true]
      by_cases hα : α.2 = 0
      · have hc : (if α.2 = 0 then c else (0 : ℂ)) = c := by simp [hα]
        rw [hc]
      · have h0 : (if α.2 = 0 then c else (0 : ℂ)) = 0 := by simp [hα]
        rw [h0, hz0]
        exact logPlusNorm_nonneg c
    · have h0 : (if w = [] then (if α.2 = 0 then c else (0 : ℂ)) else (0 : ℂ))
          = 0 := by simp [hnil]
      rw [h0, hz0]
      exact logPlusNorm_nonneg c
  | input i =>
    intro sign α w hsubW hw
    have hjet : (polyRawFamily_evalAux (PacketPolynomial.input i)
        E_domain E L hL sign α).1.jet w z = (E i sign α).jet w z := rfl
    rw [hjet]
    simp only [polyRawLogBound]
    exact hBin i sign α w hsubW
  | add f g ihf ihg =>
    intro sign α w hsubW hw
    have hadd : (polyRawFamily_evalAux (PacketPolynomial.add f g)
        E_domain E L hL sign α).1.jet w z
        = (polyRawFamily_evalAux f E_domain E L hL sign α).1.jet w z
          + (polyRawFamily_evalAux g E_domain E L hL sign α).1.jet w z := rfl
    have hBf := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ)
      hBin0 hNf0 (Nat.cast_nonneg _) f
    have hBg := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ)
      hBin0 hNf0 (Nat.cast_nonneg _) g
    have h2 := logPlusNorm_add_le
      ((polyRawFamily_evalAux f E_domain E L hL sign α).1.jet w z)
      ((polyRawFamily_evalAux g E_domain E L hL sign α).1.jet w z)
    have hmax : max
          (logPlusNorm ((polyRawFamily_evalAux f E_domain E L hL sign α).1.jet w z))
          (logPlusNorm
            ((polyRawFamily_evalAux g E_domain E L hL sign α).1.jet w z))
        ≤ polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
          + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g := by
      rcases le_total
        (logPlusNorm ((polyRawFamily_evalAux f E_domain E L hL sign α).1.jet w z))
        (logPlusNorm
          ((polyRawFamily_evalAux g E_domain E L hL sign α).1.jet w z)) with
        hle | hle
      · rw [max_eq_right hle]
        linarith [ihg sign α w hsubW hw, hBf]
      · rw [max_eq_left hle]
        linarith [ihf sign α w hsubW hw, hBg]
    rw [hadd]
    simp only [polyRawLogBound]
    exact h2.trans (by linarith [hmax])
  | mul f g ihf ihg =>
    intro sign α w hsubW hw
    have hmul : (polyRawFamily_evalAux (PacketPolynomial.mul f g)
        E_domain E L hL sign α).1.jet w z
        = (rawProductEvaluation (polyRawFamily A f) (polyRawFamily A g)
          sign α.1 α.2 (qEvalDomain E_domain) T.input L
          (fun fib => (polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1)
          (fun fib => (polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1)
          (fun fib => (polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).2)
          (fun fib => (polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).2)).jet
          w z := rfl
    have hle := rawProductEvaluation_jet_logLe (A := polyRawFamily A f)
      (B := polyRawFamily A g) sign α.1 α.2
      (qEvalDomain E_domain) T.input L
      (fun fib => (polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1)
      (fun fib => (polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1)
      (fun fib => (polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).2)
      (fun fib => (polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).2)
      w z hz
    have hNs0 : (0 : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := Nat.cast_nonneg _
    have hBf := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ)
      hBin0 hNf0 hNs0 f
    have hBg := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ)
      hBin0 hNf0 hNs0 g
    have hsub : ∀ (fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
          sign α.1 α.2) (qp : List (ComplexDerivativeSlot (n + k)) ×
          List (ComplexDerivativeSlot (n + k))),
        qp ∈ wordSplits w →
        logPlusNorm
            ((polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
              qp.1 z)
          + logPlusNorm
            ((polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
              qp.2 z)
          ≤ polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
            + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g := by
      intro fib qp hq
      have hlen := wordSplits_length w qp hq
      have h1 : qp.1.length ≤ K := by omega
      have h2 : qp.2.length ≤ K := by omega
      have hsub1 : qp.1.Sublist W := ((wordSplits_sublist w qp hq).1).trans hsubW
      have hsub2 : qp.2.Sublist W := ((wordSplits_sublist w qp hq).2).trans hsubW
      exact add_le_add (ihf _ _ _ hsub1 h1) (ihg _ _ _ hsub2 h2)
    have hlenW : (((wordSplits w).length : ℕ) : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by
      rw [wordSplits_card]
      exact Nat.cast_le.mpr (pow_le_pow_right₀ one_le_two hw)
    have hinner : ∀ fib : RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign α.1 α.2,
        ((wordSplits w).length : ℝ) * Real.log 2
          + ((wordSplits w).map fun qp =>
            logPlusNorm
              ((polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
                qp.1 z)
              + logPlusNorm
                ((polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
                  qp.2 z)).sum
        ≤ ((2 ^ K : ℕ) : ℝ) * Real.log 2
          + ((2 ^ K : ℕ) : ℝ)
            * (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
              + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g) := by
      intro fib
      have hlenEq : ((((wordSplits w).map fun qp =>
          logPlusNorm
            ((polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
              qp.1 z)
            + logPlusNorm
              ((polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
                qp.2 z)).length : ℕ) : ℝ)
          = (((wordSplits w).length : ℕ) : ℝ) := by
        rw [List.length_map]
      have hsum := list_sum_le_length_mul _ _
        (fun b hb => by
          obtain ⟨qp, hq, rfl⟩ := List.mem_map.mp hb
          exact hsub fib qp hq)
      rw [hlenEq] at hsum
      have hsplit : ((wordSplits w).length : ℝ) * Real.log 2
          ≤ ((2 ^ K : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hlenW real_log_two_nonneg
      have hmap : ((wordSplits w).map fun qp =>
            logPlusNorm
              ((polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
                qp.1 z)
              + logPlusNorm
                ((polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
                  qp.2 z)).sum
          ≤ ((2 ^ K : ℕ) : ℝ)
            * (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
              + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g) :=
        hsum.trans (mul_le_mul_of_nonneg_right hlenW (add_nonneg hBf hBg))
      exact add_le_add hsplit hmap
    have houter : ∑ fib ∈ (Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
          (polyRawFamily A g) sign α.1 α.2)),
          (((wordSplits w).length : ℝ) * Real.log 2
            + ((wordSplits w).map fun qp =>
              logPlusNorm
                ((polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
                  qp.1 z)
                + logPlusNorm
                  ((polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
                    qp.2 z)).sum)
        ≤ ((Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
            (polyRawFamily A g) sign α.1 α.2)).card : ℝ)
          * (((2 ^ K : ℕ) : ℝ) * Real.log 2
            + ((2 ^ K : ℕ) : ℝ)
              * (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
                + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g)) := by
      have h2 := Finset.sum_le_sum
        (fun fib (_ : fib ∈ (Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
          (polyRawFamily A g) sign α.1 α.2))) => hinner fib)
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      exact h2
    have hfib := hFiber (polyRawFamily A f) (polyRawFamily A g) sign α.1 α.2
    have hcardU : (((Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign α.1 α.2)).card : ℕ) : ℝ) ≤ Nf := by
      rw [Finset.card_univ, Fintype.card_coe]
      exact hfib
    have hC0 : 0 ≤ ((2 ^ K : ℕ) : ℝ) * Real.log 2
        + ((2 ^ K : ℕ) : ℝ)
          * (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
          + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g) :=
      add_nonneg (mul_nonneg hNs0 real_log_two_nonneg)
        (mul_nonneg hNs0 (add_nonneg hBf hBg))
    have hlead : ((Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign α.1 α.2)).card : ℝ) * Real.log 2
        ≤ Nf * Real.log 2 :=
      mul_le_mul_of_nonneg_right hcardU real_log_two_nonneg
    have hrest : ∑ fib ∈ (Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign α.1 α.2)),
          (((wordSplits w).length : ℝ) * Real.log 2
            + ((wordSplits w).map fun qp =>
              logPlusNorm
                ((polyRawFamily_evalAux f E_domain E L hL sign ⟨α.1, fib.val.1⟩).1.jet
                  qp.1 z)
                + logPlusNorm
                  ((polyRawFamily_evalAux g E_domain E L hL sign ⟨α.1, fib.val.2⟩).1.jet
                    qp.2 z)).sum)
        ≤ Nf * (((2 ^ K : ℕ) : ℝ) * Real.log 2
          + ((2 ^ K : ℕ) : ℝ)
            * (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
              + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g)) :=
      houter.trans (mul_le_mul_of_nonneg_right hcardU hC0)
    rw [hmul]
    simp only [polyRawLogBound]
    exact hle.trans (add_le_add hlead hrest)

/-- Q raw log-jets with band- and sublist-scoped input bounds: the queried
target is a band label whose entries all satisfy `P`, `P` is closed under
fiber steps, and input bounds are needed only on `P`-members and subwords.
This matches input-label membership (closed by `fiber_closed_input`) and
derivative scope (`derivatives_sub`) simultaneously. -/
theorem polyRawFamily_jet_logLe_bandScoped
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E_domain : Fin s → Bool → PacketLabel m → Set ℂ)
    (E : ∀ j sign' α', LiftedEvaluation ((A.core j).raw sign' α')
      (E_domain j sign' α') T.input)
    (L : Tag) (hL : ∀ j sign' α', (E j sign' α').lift = L)
    (Blin Nf : ℝ) (K : ℕ) (hBin0 : 0 ≤ Blin) (hNf0 : 0 ≤ Nf)
    (hFiber : ∀ (A' B' : RawCoefficientFamily Tag m n k b) (sign : Bool)
      (d : Fin (m + 1)) (μ : Space d.val),
      ((rawProductFiberFinset A' B' sign d μ).card : ℝ) ≤ Nf)
    (z : ℂ) (hz : z ∈ qEvalDomain E_domain)
    (W : List (ComplexDerivativeSlot (n + k)))
    (P : Fin s → Bool → PacketLabel m → Prop)
    (hPclosed : ∀ (e : Fin s) (sign' : Bool) (j' : Fin m)
      (π sub : Space j'.val),
      P e sign' ⟨j'.castSucc, π⟩ → polyFiberStep A sign' j' π sub →
        P e sign' ⟨j'.castSucc, sub⟩)
    (hBin : ∀ (e : Fin s) (sign' : Bool) (j' : Fin m) (π : Space j'.val)
      (u : List (ComplexDerivativeSlot (n + k))),
      P e sign' ⟨j'.castSucc, π⟩ → u.Sublist W →
        logPlusNorm ((E e sign' ⟨j'.castSucc, π⟩).jet u z) ≤ Blin)
    (p : PacketPolynomial s) :
    ∀ (sign : Bool) (j : Fin m) (pre : Space j.val),
    (∀ e, P e sign ⟨j.castSucc, pre⟩) →
    ∀ (w : List (ComplexDerivativeSlot (n + k))),
    w.Sublist W → w.length ≤ K →
    logPlusNorm ((polyRawFamily_evalAux p E_domain E L hL sign
      ⟨j.castSucc, pre⟩).1.jet w z)
      ≤ polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) p := by
  induction p with
  | constant c =>
    intro sign j pre hP w hsubW hw
    have hjet : (polyRawFamily_evalAux (PacketPolynomial.constant c)
        E_domain E L hL sign ⟨j.castSucc, pre⟩).1.jet w z
        = (if w = [] then (if pre = 0 then c else 0) else 0) := rfl
    have hz0 : logPlusNorm (0 : ℂ) = 0 := by
      simp only [logPlusNorm, norm_zero, max_eq_left zero_le_one, Real.log_one]
    rw [hjet]
    simp only [polyRawLogBound]
    by_cases hnil : w = []
    · subst hnil
      simp only [ite_true]
      by_cases hα : pre = 0
      · have hc : (if pre = 0 then c else (0 : ℂ)) = c := by simp [hα]
        rw [hc]
      · have h0 : (if pre = 0 then c else (0 : ℂ)) = 0 := by simp [hα]
        rw [h0, hz0]
        exact logPlusNorm_nonneg c
    · have h0 : (if w = [] then
          (if pre = 0 then c else (0 : ℂ)) else (0 : ℂ))
          = 0 := by simp [hnil]
      rw [h0, hz0]
      exact logPlusNorm_nonneg c
  | input i =>
    intro sign j pre hP w hsubW hw
    have hjet : (polyRawFamily_evalAux (PacketPolynomial.input i)
        E_domain E L hL sign ⟨j.castSucc, pre⟩).1.jet w z
        = (E i sign ⟨j.castSucc, pre⟩).jet w z := rfl
    rw [hjet]
    simp only [polyRawLogBound]
    exact hBin i sign j pre w (hP i) hsubW
  | add f g ihf ihg =>
    intro sign j pre hP w hsubW hw
    have hadd : (polyRawFamily_evalAux (PacketPolynomial.add f g)
        E_domain E L hL sign ⟨j.castSucc, pre⟩).1.jet w z
        = (polyRawFamily_evalAux f E_domain E L hL sign
            ⟨j.castSucc, pre⟩).1.jet w z
          + (polyRawFamily_evalAux g E_domain E L hL sign
            ⟨j.castSucc, pre⟩).1.jet w z := rfl
    have hBf := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ)
      hBin0 hNf0 (Nat.cast_nonneg _) f
    have hBg := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ)
      hBin0 hNf0 (Nat.cast_nonneg _) g
    have h2 := logPlusNorm_add_le
      ((polyRawFamily_evalAux f E_domain E L hL sign
        ⟨j.castSucc, pre⟩).1.jet w z)
      ((polyRawFamily_evalAux g E_domain E L hL sign
        ⟨j.castSucc, pre⟩).1.jet w z)
    have hmax : max
          (logPlusNorm ((polyRawFamily_evalAux f E_domain E L hL sign
            ⟨j.castSucc, pre⟩).1.jet w z))
          (logPlusNorm
            ((polyRawFamily_evalAux g E_domain E L hL sign
              ⟨j.castSucc, pre⟩).1.jet w z))
        ≤ polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
          + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g := by
      rcases le_total
        (logPlusNorm ((polyRawFamily_evalAux f E_domain E L hL sign
          ⟨j.castSucc, pre⟩).1.jet w z))
        (logPlusNorm
          ((polyRawFamily_evalAux g E_domain E L hL sign
            ⟨j.castSucc, pre⟩).1.jet w z)) with
        hle | hle
      · rw [max_eq_right hle]
        linarith [ihg sign j pre hP w hsubW hw, hBf]
      · rw [max_eq_left hle]
        linarith [ihf sign j pre hP w hsubW hw, hBg]
    rw [hadd]
    simp only [polyRawLogBound]
    exact h2.trans (by linarith [hmax])
  | mul f g ihf ihg =>
    intro sign j pre hP w hsubW hw
    have hmul : (polyRawFamily_evalAux (PacketPolynomial.mul f g)
        E_domain E L hL sign ⟨j.castSucc, pre⟩).1.jet w z
        = (rawProductEvaluation (polyRawFamily A f) (polyRawFamily A g)
          sign j.castSucc pre (qEvalDomain E_domain) T.input L
          (fun fib => (polyRawFamily_evalAux f E_domain E L hL sign
            ⟨j.castSucc, fib.val.1⟩).1)
          (fun fib => (polyRawFamily_evalAux g E_domain E L hL sign
            ⟨j.castSucc, fib.val.2⟩).1)
          (fun fib => (polyRawFamily_evalAux f E_domain E L hL sign
            ⟨j.castSucc, fib.val.1⟩).2)
          (fun fib => (polyRawFamily_evalAux g E_domain E L hL sign
            ⟨j.castSucc, fib.val.2⟩).2)).jet
          w z := rfl
    have hle := rawProductEvaluation_jet_logLe (A := polyRawFamily A f)
      (B := polyRawFamily A g) sign j.castSucc pre
      (qEvalDomain E_domain) T.input L
      (fun fib => (polyRawFamily_evalAux f E_domain E L hL sign
        ⟨j.castSucc, fib.val.1⟩).1)
      (fun fib => (polyRawFamily_evalAux g E_domain E L hL sign
        ⟨j.castSucc, fib.val.2⟩).1)
      (fun fib => (polyRawFamily_evalAux f E_domain E L hL sign
        ⟨j.castSucc, fib.val.1⟩).2)
      (fun fib => (polyRawFamily_evalAux g E_domain E L hL sign
        ⟨j.castSucc, fib.val.2⟩).2)
      w z hz
    have hNs0 : (0 : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := Nat.cast_nonneg _
    have hBf := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ)
      hBin0 hNf0 hNs0 f
    have hBg := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ)
      hBin0 hNf0 hNs0 g
    have hmem : ∀ fib : RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign j.castSucc pre,
        (∀ e, P e sign ⟨j.castSucc, fib.val.1⟩) ∧
          ∀ e, P e sign ⟨j.castSucc, fib.val.2⟩ := by
      intro fib
      exact ⟨fun e => hPclosed e sign j pre (fib.val.1) (hP e)
        ⟨f, g, fib, Or.inl rfl⟩,
        fun e => hPclosed e sign j pre (fib.val.2) (hP e)
        ⟨f, g, fib, Or.inr rfl⟩⟩
    have hsub : ∀ (fib : RawProductIndex (polyRawFamily A f)
          (polyRawFamily A g) sign j.castSucc pre)
          (qp : List (ComplexDerivativeSlot (n + k)) ×
          List (ComplexDerivativeSlot (n + k))),
        qp ∈ wordSplits w →
        logPlusNorm
            ((polyRawFamily_evalAux f E_domain E L hL sign
              ⟨j.castSucc, fib.val.1⟩).1.jet qp.1 z)
          + logPlusNorm
            ((polyRawFamily_evalAux g E_domain E L hL sign
              ⟨j.castSucc, fib.val.2⟩).1.jet qp.2 z)
          ≤ polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
            + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g := by
      intro fib qp hq
      have hlen := wordSplits_length w qp hq
      have h1 : qp.1.length ≤ K := by omega
      have h2 : qp.2.length ≤ K := by omega
      have hsub1 : qp.1.Sublist W :=
        ((wordSplits_sublist w qp hq).1).trans hsubW
      have hsub2 : qp.2.Sublist W :=
        ((wordSplits_sublist w qp hq).2).trans hsubW
      obtain ⟨hmemF, hmemG⟩ := hmem fib
      exact add_le_add (ihf sign j (fib.val.1) hmemF qp.1 hsub1 h1)
        (ihg sign j (fib.val.2) hmemG qp.2 hsub2 h2)
    have hlenW : (((wordSplits w).length : ℕ) : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by
      rw [wordSplits_card]
      exact Nat.cast_le.mpr (pow_le_pow_right₀ one_le_two hw)
    have hinner : ∀ fib : RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign j.castSucc pre,
        ((wordSplits w).length : ℝ) * Real.log 2
          + ((wordSplits w).map fun qp =>
            logPlusNorm
              ((polyRawFamily_evalAux f E_domain E L hL sign
                ⟨j.castSucc, fib.val.1⟩).1.jet qp.1 z)
              + logPlusNorm
                ((polyRawFamily_evalAux g E_domain E L hL sign
                  ⟨j.castSucc, fib.val.2⟩).1.jet qp.2 z)).sum
        ≤ ((2 ^ K : ℕ) : ℝ) * Real.log 2
          + ((2 ^ K : ℕ) : ℝ)
            * (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
              + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g) := by
      intro fib
      have hlenEq : ((((wordSplits w).map fun qp =>
          logPlusNorm
            ((polyRawFamily_evalAux f E_domain E L hL sign
              ⟨j.castSucc, fib.val.1⟩).1.jet qp.1 z)
            + logPlusNorm
              ((polyRawFamily_evalAux g E_domain E L hL sign
                ⟨j.castSucc, fib.val.2⟩).1.jet qp.2 z)).length : ℕ) : ℝ)
          = (((wordSplits w).length : ℕ) : ℝ) := by
        rw [List.length_map]
      have hsum := list_sum_le_length_mul _ _
        (fun b hb => by
          obtain ⟨qp, hq, rfl⟩ := List.mem_map.mp hb
          exact hsub fib qp hq)
      rw [hlenEq] at hsum
      have hsplit : ((wordSplits w).length : ℝ) * Real.log 2
          ≤ ((2 ^ K : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hlenW real_log_two_nonneg
      have hmap : ((wordSplits w).map fun qp =>
            logPlusNorm
              ((polyRawFamily_evalAux f E_domain E L hL sign
                ⟨j.castSucc, fib.val.1⟩).1.jet qp.1 z)
              + logPlusNorm
                ((polyRawFamily_evalAux g E_domain E L hL sign
                  ⟨j.castSucc, fib.val.2⟩).1.jet qp.2 z)).sum
          ≤ ((2 ^ K : ℕ) : ℝ)
            * (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
              + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g) :=
        hsum.trans (mul_le_mul_of_nonneg_right hlenW (add_nonneg hBf hBg))
      exact add_le_add hsplit hmap
    have houter : ∑ fib ∈ (Finset.univ : Finset (RawProductIndex
          (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc pre)),
          (((wordSplits w).length : ℝ) * Real.log 2
            + ((wordSplits w).map fun qp =>
              logPlusNorm
                ((polyRawFamily_evalAux f E_domain E L hL sign
                  ⟨j.castSucc, fib.val.1⟩).1.jet qp.1 z)
                + logPlusNorm
                  ((polyRawFamily_evalAux g E_domain E L hL sign
                    ⟨j.castSucc, fib.val.2⟩).1.jet qp.2 z)).sum)
        ≤ ((Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
            (polyRawFamily A g) sign j.castSucc pre)).card : ℝ)
          * (((2 ^ K : ℕ) : ℝ) * Real.log 2
            + ((2 ^ K : ℕ) : ℝ)
              * (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
                + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g)) := by
      have h2 := Finset.sum_le_sum
        (fun fib (_ : fib ∈ (Finset.univ : Finset (RawProductIndex
          (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc pre))) =>
          hinner fib)
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      exact h2
    have hfib := hFiber (polyRawFamily A f) (polyRawFamily A g)
      sign j.castSucc pre
    have hcardU : (((Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign j.castSucc pre)).card : ℕ) : ℝ) ≤ Nf := by
      rw [Finset.card_univ, Fintype.card_coe]
      exact hfib
    have hC0 : 0 ≤ ((2 ^ K : ℕ) : ℝ) * Real.log 2
        + ((2 ^ K : ℕ) : ℝ)
          * (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
          + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g) :=
      add_nonneg (mul_nonneg hNs0 real_log_two_nonneg)
        (mul_nonneg hNs0 (add_nonneg hBf hBg))
    have hlead : ((Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign j.castSucc pre)).card : ℝ) * Real.log 2
        ≤ Nf * Real.log 2 :=
      mul_le_mul_of_nonneg_right hcardU real_log_two_nonneg
    have hrest : ∑ fib ∈ (Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign j.castSucc pre)),
          (((wordSplits w).length : ℝ) * Real.log 2
            + ((wordSplits w).map fun qp =>
              logPlusNorm
                ((polyRawFamily_evalAux f E_domain E L hL sign
                  ⟨j.castSucc, fib.val.1⟩).1.jet qp.1 z)
                + logPlusNorm
                  ((polyRawFamily_evalAux g E_domain E L hL sign
                    ⟨j.castSucc, fib.val.2⟩).1.jet qp.2 z)).sum)
        ≤ Nf * (((2 ^ K : ℕ) : ℝ) * Real.log 2
          + ((2 ^ K : ℕ) : ℝ)
            * (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f
              + polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g)) :=
      houter.trans (mul_le_mul_of_nonneg_right hcardU hC0)
    rw [hmul]
    simp only [polyRawLogBound]
    exact hle.trans (add_le_add hlead hrest)

/-- Input seeds from rep coverage: neighborhood-uniform coherent reps
yield evaluations with canonical jets (no Q-seed descent needed). -/
def inputEval_ofCoverage (i : Fin s) (sign : Bool) (α : PacketLabel m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (D : Set ℂ) (L : Tag)
    (cover : ∀ z ∈ D, ∃ (W : Set ℂ) (r : ((A.core i).raw sign α).Representative),
      IsOpen W ∧ z ∈ W ∧ ((A.core i).raw sign α).tag r = L ∧
        ∀ w ∈ W ∩ D, T.input w ∈ ((A.core i).raw sign α).domain r) :
    LiftedEvaluation ((A.core i).raw sign α) D T.input :=
  evaluationOfLocalCoverage _ D T.input L cover

/-- Every packet response covers the ready ray by its seed rooms: readiness
at `u` forces the real point `(u : ℂ)` into the seed room (via
`full_forward_ray` plus `domain_subset`). Hence seed rooms with no far
real points admit no response. -/
theorem packetResponse_seedRoom_covers {Q : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation Q (A.test i)}
    (resp : PacketResponse A E) (i : ι) (u : ℝ)
    (hle : (A.test i).workingAnchor - R.backstep < u)
    (hr : resp.threshold.Ready (A.test i).path u) (sign : Bool) :
    ((u : ℂ) ∈ ((A.test i).geometry.room sign Q.firstBand).domain) :=
  resp.domain_subset i sign Q.firstBand (resp.full_forward_ray i u hle hr sign)

/-- A valid room missing every real point (thin-room witness for the
coverage gap: `full_forward_ray` can never be met on such a room, since
readiness holds eventually while `(u : ℂ)` is never inside). -/
def thinRoom : BandRoom true where
  start := 0
  lower := fun _ => 1
  good := fun _ => 2
  smooth_good := contDiffOn_const
  side := fun _ => 3
  upper := fun _ => 4
  collarWidth := fun _ => 0.05
  sideWidth := fun _ => 0.05
  continuous_lower := continuous_const
  continuous_good := continuous_const
  continuous_side := continuous_const
  continuous_upper := continuous_const
  collar_positive := fun u _ => by norm_num
  side_positive := fun u _ => by norm_num
  collar_small := fun u _ => by constructor <;> norm_num
  ordered := fun u _ => by
    refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem thinRoom_noReal (u : ℝ) : (u : ℂ) ∉ thinRoom.domain := by
  intro hu
  simp only [thinRoom, BandRoom.domain, signedHeight] at hu
  obtain ⟨_, hlo, _⟩ := hu
  norm_num at hlo

/-- Readiness over a concatenated threshold list gives readiness over each
part (common-narrowing thresholds are unions of the input narrowings). -/
theorem rateThreshold_ready_append {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} {H₁ H₂ H₃ : RateThreshold m}
    (h : H₃.comparisons = H₁.comparisons ++ H₂.comparisons) {u : ℝ}
    (hr : H₃.Ready P u) : H₁.Ready P u ∧ H₂.Ready P u := by
  constructor
  · intro e he
    exact hr e (by rw [h]; exact List.mem_append.mpr (Or.inl he))
  · intro e he
    exact hr e (by rw [h]; exact List.mem_append.mpr (Or.inr he))

/-- Narrow a room by raising `lower` and lowering `upper`, keeping starts,
contours and widths (common-narrowing surgery: starts stay put, so backstep
guards and contour agreements are inherited verbatim). -/
def bandRoom_narrow {sign : Bool} (B : BandRoom sign) (lo hi : ℝ → ℝ)
    (hlo : Continuous lo) (hhi : Continuous hi)
    (hord : ∀ u, B.start < u →
      lo u < B.good u - B.collarWidth u ∧ B.side u + B.sideWidth u < hi u) :
    BandRoom sign where
  start := B.start
  lower := lo
  good := B.good
  side := B.side
  upper := hi
  collarWidth := B.collarWidth
  sideWidth := B.sideWidth
  continuous_lower := hlo
  continuous_good := B.continuous_good
  smooth_good := B.smooth_good
  continuous_side := B.continuous_side
  continuous_upper := hhi
  collar_positive := B.collar_positive
  side_positive := B.side_positive
  collar_small := B.collar_small
  ordered := fun u hu =>
    ⟨(hord u hu).1, (B.ordered u hu).2.1, (hord u hu).2⟩

/-- A narrowed room lies inside the original. -/
theorem bandRoom_narrow_domain {sign : Bool} (B : BandRoom sign)
    (lo hi : ℝ → ℝ) (hlo : Continuous lo) (hhi : Continuous hi)
    (hord : ∀ u, B.start < u →
      lo u < B.good u - B.collarWidth u ∧ B.side u + B.sideWidth u < hi u)
    (hlo_le : ∀ u, B.start < u → B.lower u ≤ lo u)
    (hhi_le : ∀ u, B.start < u → hi u ≤ B.upper u) :
    (bandRoom_narrow B lo hi hlo hhi hord).domain ⊆ B.domain := by
  intro z hz
  obtain ⟨hs, hlo_mem, hhi_mem⟩ := hz
  exact ⟨hs, lt_of_le_of_lt (hlo_le _ hs) hlo_mem,
    lt_of_lt_of_le hhi_mem (hhi_le _ hs)⟩

/-- Determination comparison between Q tests and input narrowed tests
(per-leg transfer hypothesis: input determination scales are affinely
dominated by the Q scales on shared points, so input growth bounds
transport to Q growth bounds with the `raw_growth` shape). -/
structure QDetCompare {Rq Rin : PacketRequest m n k b} {ι : Type}
    (Qtests : ι → PacketTest F n b Rq) (Itests : ι → PacketTest F n b Rin) where
  K₁ : ℝ
  K₂ : ℝ
  K₁_nonneg : 0 ≤ K₁
  compare : ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
    z ∈ ((Qtests i).geometry.room sign j).domain →
    z ∈ ((Itests i).geometry.room sign j).domain →
    (((Itests i).geometry.determination sign j).scale j z).re
      ≤ K₁ * (((Qtests i).geometry.determination sign j).scale j z).re + K₂

/-- Input family transported from Q seeds over the ambient core. -/
abbrev transportedCFamily (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι) :
    ControlledPacketTests F b (D.plan R).working ι :=
  controlledFamily_refineTransport (compat.refine_C R) (compat.taylor_eq_C R) seeds

/-- Input family transported from Q seeds over one tuple entry. -/
abbrev transportedInputFamily (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι) (j : Fin s) :
    ControlledPacketTests F b ((A.data j).plan R).working ι :=
  controlledFamily_refineTransport (compat.refine_input R j)
    (compat.taylor_eq_input R j) seeds

/-- Owner-supplied input side for the conditional estimates leg: transported
evaluations with matching lifts, the input responses obtained from them
(the owner applies each input's estimates), and determination comparison
against the Q seeds. -/
structure PolyEstimatesInput (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i)) where
  evalC : ∀ i, PacketEvaluation C
    ((transportedCFamily plan D compat seeds).test i)
  liftC : ∀ i sign j, (evalC i).lift sign j = (Qeval i).lift sign j
  respC : PacketResponse (transportedCFamily plan D compat seeds) evalC
  detC : QDetCompare (fun i => seeds.test i) (fun i => respC.family.test i)
  evalIn : ∀ (j : Fin s) (i : ι), PacketEvaluation (A.core j)
    ((transportedInputFamily plan D compat seeds j).test i)
  liftIn : ∀ (j : Fin s) (i : ι) (sign : Bool) (jj : Fin m),
    (evalIn j i).lift sign jj = (Qeval i).lift sign jj
  respIn : ∀ (j : Fin s),
    PacketResponse (transportedInputFamily plan D compat seeds j) (evalIn j)
  detIn : ∀ (j : Fin s), QDetCompare (fun i => seeds.test i)
    (fun i => (respIn j).family.test i)

/-- A common narrowing for conditional estimates starts at the prescribed backstep of each
seed and clears the input room starts. It records per-input room-order compatibility against the
seed contours, input-threshold shape subsumption by the seed threshold
(the response threshold takes seed shapes with dominating values), and a
lower bound on Q determination scales. Source: 02-flags.tex:288–291, 04-calculus.tex:46–53. -/
structure QCommonNarrowing (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval) where
  start : ι → ℝ
  start_seed : ∀ (i : ι) (sign : Bool) (j : Fin m),
    ((seeds.test i).geometry.room sign j).start ≤ start i
  start_C : ∀ (i : ι) (sign : Bool) (j : Fin m),
    ((inputs.respC.family.test i).geometry.room sign j).start ≤ start i
  start_in : ∀ (k : Fin s) (i : ι) (sign : Bool) (j : Fin m),
    (((inputs.respIn k).family.test i).geometry.room sign j).start ≤ start i
  start_guard : ∀ (i : ι),
    start i = (seeds.test i).workingAnchor - (plan R).working.backstep
  /-- Raised seed rooms are covered by the input narrowings (transfer
  points). -/
  cover_C : ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ), start i < z.re →
    z ∈ ((seeds.test i).geometry.room sign j).domain →
    z ∈ ((inputs.respC.family.test i).geometry.room sign j).domain
  cover_in : ∀ (k : Fin s) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
    start i < z.re →
    z ∈ ((seeds.test i).geometry.room sign j).domain →
    z ∈ (((inputs.respIn k).family.test i).geometry.room sign j).domain
  /-- Raised seed rooms below their sides are covered below the sides of the
  input narrowings (start-only narrowings keep the sides). -/
  cover_Below_C : ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ), start i < z.re →
    z ∈ ((seeds.test i).geometry.room sign j).belowSide →
    z ∈ ((inputs.respC.family.test i).geometry.room sign j).belowSide
  cover_Below_in : ∀ (k : Fin s) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
    start i < z.re →
    z ∈ ((seeds.test i).geometry.room sign j).belowSide →
    z ∈ (((inputs.respIn k).family.test i).geometry.room sign j).belowSide
  /-- Narrowed collars are covered by the ambient input family collars
  (same flavor as `cover_C`; follows from start-only input narrowings
  with preserved contours). Needed for `background_join` transfer. -/
  cover_Collar_C : ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
    start i < z.re →
    z ∈ ((seeds.test i).geometry.room sign j).collar →
    z ∈ (((inputs.respC.family.test i).geometry.room sign j).collar)
  /-- Narrowed fringes are covered by the ambient input family fringes.
  Needed for `background_fringe` transfer. -/
  cover_Fringe_C : ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
    start i < z.re →
    z ∈ ((seeds.test i).geometry.room sign j).fringe →
    z ∈ (((inputs.respC.family.test i).geometry.room sign j).fringe)
  /-- Narrowed collars/fringes are covered by each tuple input family
  (same flavor as `cover_in`; needed for tuple transition-remainder
  transfer, whose estimates live on tuple narrowings). -/
  cover_Collar_in : ∀ (k : Fin s) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
    start i < z.re →
    z ∈ ((seeds.test i).geometry.room sign j).collar →
    z ∈ ((((inputs.respIn k).family.test i).geometry.room sign j).collar)
  cover_Fringe_in : ∀ (k : Fin s) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
    start i < z.re →
    z ∈ ((seeds.test i).geometry.room sign j).fringe →
    z ∈ ((((inputs.respIn k).family.test i).geometry.room sign j).fringe)
  shapes_C : ∀ e ∈ inputs.respC.threshold.comparisons,
    ∃ t ∈ seeds.threshold.comparisons, e.1 = t.1
  shapes_in : ∀ (k : Fin s) (e : RateExpression m × ℝ),
    e ∈ (inputs.respIn k).threshold.comparisons →
    ∃ t ∈ seeds.threshold.comparisons, e.1 = t.1
  scale_ge : ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
    z ∈ ((seeds.test i).geometry.room sign j).domain →
    1 ≤ ((((seeds.test i).geometry.determination sign j).scale j z).re)

/-- Exceptional constants are nonnegative (path data: `1`, `log (2 + x)`
for `x > 0`, or `0`). -/
theorem path_enteringExceptional_nonneg {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  have hcase : ∀ (o : Option ℝ), (∀ x, o = some x → 0 < x) →
      0 ≤ match o with | none => (1 : ℝ) | some x => Real.log (2 + x) := by
    intro o ho
    cases o with
    | none => norm_num
    | some x =>
      have hx : 0 < x := ho x rfl
      have h21 : (1 : ℝ) < 2 + x := by linarith
      exact le_of_lt (Real.log_pos h21)
  unfold FreePath.enteringExceptional
  split_ifs with h
  · unfold FreePath.exceptional
    exact hcase _ (fun x hx => P.uncapped_positive _ _ hx)
  · norm_num

/-- Raise a room's start, keeping everything else (left-edge shrink for
common narrowings; all start-relative fields weaken). -/
def bandRoom_raiseStart {sign : Bool} (B : BandRoom sign) (S : ℝ)
    (hS : B.start ≤ S) : BandRoom sign where
  start := S
  lower := B.lower
  good := B.good
  side := B.side
  upper := B.upper
  collarWidth := B.collarWidth
  sideWidth := B.sideWidth
  continuous_lower := B.continuous_lower
  continuous_good := B.continuous_good
  continuous_side := B.continuous_side
  continuous_upper := B.continuous_upper
  smooth_good := B.smooth_good.mono (Set.Ioi_subset_Ioi hS)
  collar_positive := fun u hu => B.collar_positive u (lt_of_le_of_lt hS hu)
  side_positive := fun u hu => B.side_positive u (lt_of_le_of_lt hS hu)
  collar_small := fun u hu => B.collar_small u (lt_of_le_of_lt hS hu)
  ordered := fun u hu => B.ordered u (lt_of_le_of_lt hS hu)

/-- Room inclusion from start/height comparisons (every narrowing
inclusion — against the current room, the target rooms and the seed). -/
theorem bandRoom_domain_mono {sign : Bool} (B C : BandRoom sign)
    (hS : C.start ≤ B.start)
    (hlo : ∀ u, B.start < u → C.lower u ≤ B.lower u)
    (hhi : ∀ u, B.start < u → B.upper u ≤ C.upper u) :
    B.domain ⊆ C.domain := by
  intro z hz
  obtain ⟨hs, hlo_mem, hhi_mem⟩ := hz
  exact ⟨lt_of_le_of_lt hS hs, lt_of_le_of_lt (hlo _ hs) hlo_mem,
    lt_of_lt_of_le hhi_mem (hhi _ hs)⟩


/-- Nonnegative mapped list sums. -/
theorem list_map_sum_nonneg {α : Type*} (l : List α) (f : α → ℝ)
    (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    linarith

/-- Members are bounded by the sum over a nonnegative list. -/
theorem list_mem_le_sum : ∀ (l : List ℝ) (x : ℝ),
    (∀ y ∈ l, 0 ≤ y) → x ∈ l → x ≤ l.sum := by
  intro l
  induction l with
  | nil => intro x h hx; simp at hx
  | cons a l ih =>
    intro x h hx
    simp only [List.mem_cons] at hx
    simp only [List.sum_cons]
    have hnn : 0 ≤ l.sum := by
      have h := list_map_sum_nonneg l id
        (fun b hb => h b (List.mem_cons_of_mem a hb))
      rwa [List.map_id] at h
    rcases hx with rfl | hmem
    · linarith [hnn]
    · have hm := ih x (fun y hy => h y (List.mem_cons_of_mem a hy)) hmem
      have ha : (0 : ℝ) ≤ a := h a List.mem_cons_self
      linarith

/-- Dominance margin over all threshold values (seed, ambient, tuple,
response and bounds thresholds). -/
def thresholdDomMargin (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval) : ℝ :=
  2 * (((seeds.threshold.comparisons.map fun e => |e.2|).sum)
    + ((inputs.respC.threshold.comparisons.map fun e => |e.2|).sum)
    + ∑ k : Fin s,
      (((inputs.respIn k).threshold.comparisons.map fun e => |e.2|).sum)
    + ((inputs.respC.bounds.threshold.comparisons.map fun e => |e.2|).sum)
    + ∑ k : Fin s,
      ((((inputs.respIn k).bounds.threshold).comparisons.map fun e => |e.2|).sum))

/-- The margin is nonnegative. -/
theorem thresholdDomMargin_nonneg (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval) :
    0 ≤ thresholdDomMargin plan D compat seeds Qeval inputs := by
  have h1 : 0 ≤ ((seeds.threshold.comparisons.map fun e => |e.2|).sum) := by
    apply list_map_sum_nonneg
    intro a _
    exact abs_nonneg _
  have h2 : 0 ≤ ((inputs.respC.threshold.comparisons.map fun e => |e.2|).sum) := by
    apply list_map_sum_nonneg
    intro a _
    exact abs_nonneg _
  have h3 : 0 ≤ ∑ k : Fin s,
      (((inputs.respIn k).threshold.comparisons.map fun e => |e.2|).sum) := by
    apply Finset.sum_nonneg
    intro k _
    apply list_map_sum_nonneg
    intro a _
    exact abs_nonneg _
  have h4 : 0 ≤
      ((inputs.respC.bounds.threshold.comparisons.map fun e => |e.2|).sum) := by
    apply list_map_sum_nonneg
    intro a _
    exact abs_nonneg _
  have h5 : 0 ≤ ∑ k : Fin s,
      ((((inputs.respIn k).bounds.threshold).comparisons.map fun e => |e.2|).sum) := by
    apply Finset.sum_nonneg
    intro k _
    apply list_map_sum_nonneg
    intro a _
    exact abs_nonneg _
  simp only [thresholdDomMargin]
  linarith [h1, h2, h3, h4, h5]

/-- Ambient threshold values are dominated by the margin over seed values. -/
theorem thresholdDom_Cside (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (e : RateExpression m × ℝ)
    (he : e ∈ inputs.respC.threshold.comparisons)
    (t : RateExpression m × ℝ)
    (ht : t ∈ seeds.threshold.comparisons) :
    e.2 - t.2 ≤ thresholdDomMargin plan D compat seeds Qeval inputs := by
  have hCnn : ∀ x ∈ (inputs.respC.threshold.comparisons.map fun e => |e.2|),
      0 ≤ x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _
  have hSnn : ∀ x ∈ (seeds.threshold.comparisons.map fun e => |e.2|),
      0 ≤ x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _
  have h1 : |e.2|
      ≤ ((inputs.respC.threshold.comparisons.map fun e => |e.2|).sum) :=
    list_mem_le_sum _ _ hCnn (List.mem_map.mpr ⟨e, he, rfl⟩)
  have h2 : |t.2| ≤ ((seeds.threshold.comparisons.map fun e => |e.2|).sum) :=
    list_mem_le_sum _ _ hSnn (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hneg : -t.2 ≤ |t.2| := by
    have h := le_abs_self (-t.2)
    rwa [abs_neg] at h
  have gS : 0 ≤ ((seeds.threshold.comparisons.map fun e => |e.2|).sum) :=
    list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _)
  have gC : 0 ≤ ((inputs.respC.threshold.comparisons.map fun e => |e.2|).sum) :=
    list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _)
  have gT : 0 ≤ ∑ k : Fin s,
      (((inputs.respIn k).threshold.comparisons.map fun e => |e.2|).sum) := by
    apply Finset.sum_nonneg
    intro k _
    exact list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _)
  have gD : 0 ≤
      ((inputs.respC.bounds.threshold.comparisons.map fun e => |e.2|).sum) :=
    list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _)
  have gE : 0 ≤ ∑ k : Fin s,
      ((((inputs.respIn k).bounds.threshold).comparisons.map fun e => |e.2|).sum) := by
    apply Finset.sum_nonneg
    intro k _
    exact list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _)
  simp only [thresholdDomMargin]
  linarith [h1, h2, le_abs_self (e.2), hneg, gS, gC, gT, gD, gE]

/-- Tuple threshold values are dominated by the margin over seed values. -/
theorem thresholdDom_Iside (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (k : Fin s) (e : RateExpression m × ℝ)
    (he : e ∈ (inputs.respIn k).threshold.comparisons)
    (t : RateExpression m × ℝ)
    (ht : t ∈ seeds.threshold.comparisons) :
    e.2 - t.2 ≤ thresholdDomMargin plan D compat seeds Qeval inputs := by
  have hknn : ∀ (k : Fin s) (x : ℝ),
      x ∈ (((inputs.respIn k).threshold.comparisons.map fun e => |e.2|)) →
      0 ≤ x := by
    intro k x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _
  have hSnn : ∀ x ∈ (seeds.threshold.comparisons.map fun e => |e.2|),
      0 ≤ x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _
  have h1 : |e.2|
      ≤ ∑ k : Fin s,
        (((inputs.respIn k).threshold.comparisons.map fun e => |e.2|).sum) := by
    have hm : |e.2|
        ≤ (((inputs.respIn k).threshold.comparisons.map fun e => |e.2|).sum) :=
      list_mem_le_sum _ _ (hknn k) (List.mem_map.mpr ⟨e, he, rfl⟩)
    have hle : (((inputs.respIn k).threshold.comparisons.map fun e => |e.2|).sum)
        ≤ ∑ k : Fin s,
          (((inputs.respIn k).threshold.comparisons.map fun e => |e.2|).sum) :=
      Finset.single_le_sum (f := fun k : Fin s =>
          (((inputs.respIn k).threshold.comparisons.map fun e => |e.2|).sum))
        (fun k _ => list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _))
        (Finset.mem_univ k)
    exact hm.trans hle
  have h2 : |t.2| ≤ ((seeds.threshold.comparisons.map fun e => |e.2|).sum) :=
    list_mem_le_sum _ _ hSnn (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hneg : -t.2 ≤ |t.2| := by
    have h := le_abs_self (-t.2)
    rwa [abs_neg] at h
  have gS : 0 ≤ ((seeds.threshold.comparisons.map fun e => |e.2|).sum) :=
    list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _)
  have gC : 0 ≤ ((inputs.respC.threshold.comparisons.map fun e => |e.2|).sum) :=
    list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _)
  have gT : 0 ≤ ∑ k : Fin s,
      (((inputs.respIn k).threshold.comparisons.map fun e => |e.2|).sum) := by
    apply Finset.sum_nonneg
    intro k _
    exact list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _)
  have gD : 0 ≤
      ((inputs.respC.bounds.threshold.comparisons.map fun e => |e.2|).sum) :=
    list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _)
  have gE : 0 ≤ ∑ k : Fin s,
      ((((inputs.respIn k).bounds.threshold).comparisons.map fun e => |e.2|).sum) := by
    apply Finset.sum_nonneg
    intro k _
    exact list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _)
  simp only [thresholdDomMargin]
  linarith [h1, h2, le_abs_self (e.2), hneg, gS, gC, gT, gD, gE]

/-- Ambient bounds-threshold values are dominated by the margin. -/
theorem thresholdDom_BCside (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (e : RateExpression m × ℝ)
    (he : e ∈ inputs.respC.bounds.threshold.comparisons)
    (t : RateExpression m × ℝ)
    (ht : t ∈ seeds.threshold.comparisons) :
    e.2 - t.2 ≤ thresholdDomMargin plan D compat seeds Qeval inputs := by
  have hBnn : ∀ x ∈ (inputs.respC.bounds.threshold.comparisons.map fun e => |e.2|),
      0 ≤ x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _
  have hSnn : ∀ x ∈ (seeds.threshold.comparisons.map fun e => |e.2|),
      0 ≤ x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _
  have h1 : |e.2|
      ≤ ((inputs.respC.bounds.threshold.comparisons.map fun e => |e.2|).sum) :=
    list_mem_le_sum _ _ hBnn (List.mem_map.mpr ⟨e, he, rfl⟩)
  have h2 : |t.2| ≤ ((seeds.threshold.comparisons.map fun e => |e.2|).sum) :=
    list_mem_le_sum _ _ hSnn (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hneg : -t.2 ≤ |t.2| := by
    have h := le_abs_self (-t.2)
    rwa [abs_neg] at h
  have gS : 0 ≤ ((seeds.threshold.comparisons.map fun e => |e.2|).sum) :=
    list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _)
  have gC : 0 ≤ ((inputs.respC.threshold.comparisons.map fun e => |e.2|).sum) :=
    list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _)
  have gT : 0 ≤ ∑ k : Fin s,
      (((inputs.respIn k).threshold.comparisons.map fun e => |e.2|).sum) := by
    apply Finset.sum_nonneg
    intro k _
    exact list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _)
  have gD : 0 ≤
      ((inputs.respC.bounds.threshold.comparisons.map fun e => |e.2|).sum) :=
    list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _)
  have gE : 0 ≤ ∑ k : Fin s,
      ((((inputs.respIn k).bounds.threshold).comparisons.map fun e => |e.2|).sum) := by
    apply Finset.sum_nonneg
    intro k _
    exact list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _)
  simp only [thresholdDomMargin]
  linarith [h1, h2, le_abs_self (e.2), hneg, gS, gC, gT, gD, gE]

/-- Tuple bounds-threshold values are dominated by the margin. -/
theorem thresholdDom_BIside (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (k : Fin s) (e : RateExpression m × ℝ)
    (he : e ∈ (inputs.respIn k).bounds.threshold.comparisons)
    (t : RateExpression m × ℝ)
    (ht : t ∈ seeds.threshold.comparisons) :
    e.2 - t.2 ≤ thresholdDomMargin plan D compat seeds Qeval inputs := by
  have hknn : ∀ (x : ℝ),
      x ∈ (((inputs.respIn k).bounds.threshold.comparisons.map fun e => |e.2|)) →
      0 ≤ x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _
  have hSnn : ∀ x ∈ (seeds.threshold.comparisons.map fun e => |e.2|),
      0 ≤ x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _
  have h1 : |e.2|
      ≤ ∑ k : Fin s,
        (((inputs.respIn k).bounds.threshold.comparisons.map fun e => |e.2|).sum) := by
    have hm : |e.2|
        ≤ (((inputs.respIn k).bounds.threshold.comparisons.map fun e => |e.2|).sum) :=
      list_mem_le_sum _ _ (hknn) (List.mem_map.mpr ⟨e, he, rfl⟩)
    have hle : (((inputs.respIn k).bounds.threshold.comparisons.map fun e => |e.2|).sum)
        ≤ ∑ k : Fin s,
          (((inputs.respIn k).bounds.threshold.comparisons.map fun e => |e.2|).sum) :=
      Finset.single_le_sum (f := fun k : Fin s =>
          (((inputs.respIn k).bounds.threshold.comparisons.map fun e => |e.2|).sum))
        (fun k _ => list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _))
        (Finset.mem_univ k)
    exact hm.trans hle
  have h2 : |t.2| ≤ ((seeds.threshold.comparisons.map fun e => |e.2|).sum) :=
    list_mem_le_sum _ _ hSnn (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hneg : -t.2 ≤ |t.2| := by
    have h := le_abs_self (-t.2)
    rwa [abs_neg] at h
  have gS : 0 ≤ ((seeds.threshold.comparisons.map fun e => |e.2|).sum) :=
    list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _)
  have gC : 0 ≤ ((inputs.respC.threshold.comparisons.map fun e => |e.2|).sum) :=
    list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _)
  have gT : 0 ≤ ∑ k : Fin s,
      (((inputs.respIn k).threshold.comparisons.map fun e => |e.2|).sum) := by
    apply Finset.sum_nonneg
    intro k _
    exact list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _)
  have gD : 0 ≤
      ((inputs.respC.bounds.threshold.comparisons.map fun e => |e.2|).sum) :=
    list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _)
  have gE : 0 ≤ ∑ k : Fin s,
      (((inputs.respIn k).bounds.threshold.comparisons.map fun e => |e.2|).sum) := by
    apply Finset.sum_nonneg
    intro k _
    exact list_map_sum_nonneg _ _ (fun a _ => abs_nonneg _)
  simp only [thresholdDomMargin]
  linarith [h1, h2, le_abs_self (e.2), hneg, gS, gC, gT, gD, gE]

/-- Common response threshold: seed shapes with dominating values. -/
def commonThreshold (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval) :
    RateThreshold m where
  comparisons :=
    seeds.threshold.comparisons.map
      fun e => (e.1, e.2 + thresholdDomMargin plan D compat seeds Qeval inputs)

/-- Rate-expression evaluations agree on paths with equal reference
logarithms and equal anchors (every shape derives from them). -/
theorem rateExpression_eval_of_referenceLog_eq {m k : ℕ} {F : FlagSignature m k}
    {P Q : FreePath F} (h : P.referenceLog = Q.referenceLog) (hanchor : P.anchor = Q.anchor)
    (e : RateExpression m) (u : ℝ) : e.eval P u = e.eval Q u := by
  induction e with
  | constant c => rfl
  | logarithm j =>
    show P.referenceLog j u = Q.referenceLog j u
    rw [h]
  | scale j =>
    show Real.exp (P.referenceLog j u) = Real.exp (Q.referenceLog j u)
    rw [h]
  | speed j =>
    show deriv (P.referenceLog j) u = deriv (Q.referenceLog j) u
    rw [h]
  | add a b iha ihb =>
    show RateExpression.eval P a u + RateExpression.eval P b u = RateExpression.eval Q a u + RateExpression.eval Q b u
    rw [iha, ihb]
  | mul a b iha ihb =>
    show RateExpression.eval P a u * RateExpression.eval P b u = RateExpression.eval Q a u * RateExpression.eval Q b u
    rw [iha, ihb]
  | inv a ih =>
    show (RateExpression.eval P a u)⁻¹ = (RateExpression.eval Q a u)⁻¹
    rw [ih]
  | exp a ih =>
    show Real.exp (RateExpression.eval P a u) = Real.exp (RateExpression.eval Q a u)
    rw [ih]
  | log a ih =>
    show Real.log (RateExpression.eval P a u) = Real.log (RateExpression.eval Q a u)
    rw [ih]
  | sinceAnchor =>
    show u - P.anchor = u - Q.anchor
    rw [hanchor]

/-- Common readiness implies seed readiness (dominating values). -/
theorem commonThreshold_ready_seed (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (i : ι) (u : ℝ)
    (hr : (commonThreshold plan D compat seeds Qeval inputs).Ready
      (seeds.test i).path u) :
    seeds.threshold.Ready (seeds.test i).path u := by
  intro e he
  have hmem : (e.1, e.2 + thresholdDomMargin plan D compat seeds Qeval inputs)
      ∈ (commonThreshold plan D compat seeds Qeval inputs).comparisons := by
    simp only [commonThreshold]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  have hle := hr _ hmem
  have hD := thresholdDomMargin_nonneg plan D compat seeds Qeval inputs
  linarith [hle, hD]

/-- Common readiness implies ambient-response readiness (shapes + values). -/
theorem commonThreshold_ready_C (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) (u : ℝ)
    (hr : (commonThreshold plan D compat seeds Qeval inputs).Ready
      (seeds.test i).path u) :
    inputs.respC.threshold.Ready
      ((inputs.respC.family.test i).path) u := by
  have hreflog : ((inputs.respC.family.test i).path).referenceLog
      = ((seeds.test i).path).referenceLog := by
    obtain ⟨_, hrefeq, _, _, _, _⟩ := inputs.respC.same_inputs i
    have h2 : (((transportedCFamily plan D compat seeds).test i).path).referenceLog
        = ((seeds.test i).path).referenceLog := rfl
    exact hrefeq.symm.trans h2
  have hanchor : ((inputs.respC.family.test i).path).anchor = ((seeds.test i).path).anchor := by
    obtain ⟨_, _, _, _, hanc, _⟩ := inputs.respC.same_inputs i
    have h2 : (((transportedCFamily plan D compat seeds).test i).path).anchor = ((seeds.test i).path).anchor := rfl
    exact hanc.symm.trans h2
  intro e he
  obtain ⟨s, hs, hs1⟩ := narrow.shapes_C e he
  have hmem : (s.1, s.2 + thresholdDomMargin plan D compat seeds Qeval inputs)
      ∈ (commonThreshold plan D compat seeds Qeval inputs).comparisons := by
    simp only [commonThreshold]
    exact List.mem_map.mpr ⟨s, hs, rfl⟩
  have hle := hr _ hmem
  have hdom := thresholdDom_Cside plan D compat seeds Qeval inputs e he s hs
  have hagree := rateExpression_eval_of_referenceLog_eq hreflog hanchor s.1 u
  rw [hs1, hagree]
  linarith [hle, hdom]

/-- Common readiness implies tuple-response readiness. -/
theorem commonThreshold_ready_in (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (k : Fin s) (i : ι) (u : ℝ)
    (hr : (commonThreshold plan D compat seeds Qeval inputs).Ready
      (seeds.test i).path u) :
    (inputs.respIn k).threshold.Ready
      (((inputs.respIn k).family.test i).path) u := by
  have hreflog : (((inputs.respIn k).family.test i).path).referenceLog
      = ((seeds.test i).path).referenceLog := by
    obtain ⟨_, hrefeq, _, _, _, _⟩ := (inputs.respIn k).same_inputs i
    have h2 : (((transportedInputFamily plan D compat seeds k).test i).path).referenceLog
        = ((seeds.test i).path).referenceLog := rfl
    exact hrefeq.symm.trans h2
  have hanchor : (((inputs.respIn k).family.test i).path).anchor = ((seeds.test i).path).anchor := by
    obtain ⟨_, _, _, _, hanc, _⟩ := (inputs.respIn k).same_inputs i
    have h2 : (((transportedInputFamily plan D compat seeds k).test i).path).anchor = ((seeds.test i).path).anchor := rfl
    exact hanc.symm.trans h2
  intro e he
  obtain ⟨s, hs, hs1⟩ := narrow.shapes_in k e he
  have hmem : (s.1, s.2 + thresholdDomMargin plan D compat seeds Qeval inputs)
      ∈ (commonThreshold plan D compat seeds Qeval inputs).comparisons := by
    simp only [commonThreshold]
    exact List.mem_map.mpr ⟨s, hs, rfl⟩
  have hle := hr _ hmem
  have hdom := thresholdDom_Iside plan D compat seeds Qeval inputs k e he s hs
  have hagree := rateExpression_eval_of_referenceLog_eq hreflog hanchor s.1 u
  rw [hs1, hagree]
  linarith [hle, hdom]

/-- Common readiness implies ambient bounds-threshold readiness (shapes via
bounds then family subsumption, values via the extended margin). -/
theorem commonThreshold_ready_BC (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (i : ι) (u : ℝ)
    (hr : (commonThreshold plan D compat seeds Qeval inputs).Ready
      (seeds.test i).path u) :
    inputs.respC.bounds.threshold.Ready
      ((inputs.respC.family.test i).path) u := by
  have hreflog : ((inputs.respC.family.test i).path).referenceLog
      = ((seeds.test i).path).referenceLog := by
    obtain ⟨_, hrefeq, _, _, _, _⟩ := inputs.respC.same_inputs i
    have h2 : (((transportedCFamily plan D compat seeds).test i).path).referenceLog
        = ((seeds.test i).path).referenceLog := rfl
    exact hrefeq.symm.trans h2
  have hanchor : ((inputs.respC.family.test i).path).anchor = ((seeds.test i).path).anchor := by
    obtain ⟨_, _, _, _, hanc, _⟩ := inputs.respC.same_inputs i
    have h2 : (((transportedCFamily plan D compat seeds).test i).path).anchor = ((seeds.test i).path).anchor := rfl
    exact hanc.symm.trans h2
  intro b hb
  obtain ⟨f, hf, hf1⟩ := inputs.respC.bounds.threshold_expressions b hb
  obtain ⟨s, hs, hs1⟩ := (inputs.respC.family_threshold_expressions f hf)
  have hmem : (s.1, s.2 + thresholdDomMargin plan D compat seeds Qeval inputs)
      ∈ (commonThreshold plan D compat seeds Qeval inputs).comparisons := by
    simp only [commonThreshold]
    exact List.mem_map.mpr ⟨s, hs, rfl⟩
  have hle := hr _ hmem
  have hdom := thresholdDom_BCside plan D compat seeds Qeval inputs b hb s hs
  have hagree := rateExpression_eval_of_referenceLog_eq hreflog hanchor s.1 u
  rw [hf1, hs1, hagree]
  linarith [hle, hdom]

/-- Common readiness implies tuple bounds-threshold readiness. -/
theorem commonThreshold_ready_BI (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (e : Fin s) (i : ι) (u : ℝ)
    (hr : (commonThreshold plan D compat seeds Qeval inputs).Ready
      (seeds.test i).path u) :
    ((inputs.respIn e).bounds.threshold).Ready
      ((((inputs.respIn e).family.test i).path)) u := by
  have hreflog : ((((inputs.respIn e).family.test i).path)).referenceLog
      = ((seeds.test i).path).referenceLog := by
    obtain ⟨_, hrefeq, _, _, _, _⟩ := (inputs.respIn e).same_inputs i
    have h2 : (((transportedInputFamily plan D compat seeds e).test i).path).referenceLog
        = ((seeds.test i).path).referenceLog := rfl
    exact hrefeq.symm.trans h2
  have hanchor : ((((inputs.respIn e).family.test i).path)).anchor = ((seeds.test i).path).anchor := by
    obtain ⟨_, _, _, _, hanc, _⟩ := (inputs.respIn e).same_inputs i
    have h2 : (((transportedInputFamily plan D compat seeds e).test i).path).anchor = ((seeds.test i).path).anchor := rfl
    exact hanc.symm.trans h2
  intro b hb
  obtain ⟨f, hf, hf1⟩ := ((inputs.respIn e).bounds.threshold_expressions b hb)
  obtain ⟨s, hs, hs1⟩ := ((inputs.respIn e).family_threshold_expressions f hf)
  have hmem : (s.1, s.2 + thresholdDomMargin plan D compat seeds Qeval inputs)
      ∈ (commonThreshold plan D compat seeds Qeval inputs).comparisons := by
    simp only [commonThreshold]
    exact List.mem_map.mpr ⟨s, hs, rfl⟩
  have hle := hr _ hmem
  have hdom := thresholdDom_BIside plan D compat seeds Qeval inputs e b hb s hs
  have hagree := rateExpression_eval_of_referenceLog_eq hreflog hanchor s.1 u
  rw [hf1, hs1, hagree]
  linarith [hle, hdom]

/-- Raised rooms lie inside the original. -/
theorem raiseStart_domain_sub {sign : Bool} (B : BandRoom sign) (S : ℝ)
    (hS : B.start ≤ S) :
    (bandRoom_raiseStart B S hS).domain ⊆ B.domain :=
  bandRoom_domain_mono _ _ hS (fun _ _ => le_rfl) (fun _ _ => le_rfl)

/-- Raised collars lie inside the original collars (contours kept). -/
theorem raiseStart_collar_sub {sign : Bool} (B : BandRoom sign) (S : ℝ)
    (hS : B.start ≤ S) :
    (bandRoom_raiseStart B S hS).collar ⊆ B.collar := by
  intro z hz
  obtain ⟨hzdom, hcond⟩ := hz
  exact ⟨raiseStart_domain_sub B S hS hzdom, hcond⟩

/-- Raised fringes lie inside the original fringes. -/
theorem raiseStart_fringe_sub {sign : Bool} (B : BandRoom sign) (S : ℝ)
    (hS : B.start ≤ S) :
    (bandRoom_raiseStart B S hS).fringe ⊆ B.fringe := by
  intro z hz
  obtain ⟨hzdom, hcond⟩ := hz
  exact ⟨raiseStart_domain_sub B S hS hzdom, hcond⟩

/-- The shared start dominates the seed common start. -/
theorem narrowedCommonStart_ge (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) : (seeds.test i).geometry.commonStart ≤ narrow.start i := by
  have h1 : ((seeds.test i).geometry.room true C.firstBand).start
      ≤ narrow.start i :=
    narrow.start_seed i true C.firstBand
  have h2 : ((seeds.test i).geometry.room true C.firstBand).start
      = (seeds.test i).geometry.commonStart :=
    (seeds.test i).geometry.common_start true C.firstBand
  exact h2 ▸ h1

/-- Narrowed geometry: seed rooms with starts raised to the shared start
(the unique tiling-preserving narrowing; all other data reused). -/
def narrowedGeometry (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) : AngularGeometry (seeds.test i).path where
  room := fun sign j => bandRoom_raiseStart
    ((seeds.test i).geometry.room sign j) (narrow.start i)
    (narrow.start_seed i sign j)
  commonStart := narrow.start i
  common_start := fun sign j => rfl
  path_start :=
    le_trans (seeds.test i).geometry.path_start
      (narrowedCommonStart_ge plan D compat seeds Qeval inputs narrow i)
  determination := (seeds.test i).geometry.determination
  domain_inside := fun sign j =>
    (raiseStart_domain_sub _ _ (narrow.start_seed i sign j)).trans
      ((seeds.test i).geometry.domain_inside sign j)
  path_domain := fun sign j =>
    (raiseStart_domain_sub _ _ (narrow.start_seed i sign j)).trans
      ((seeds.test i).geometry.path_domain sign j)
  sideWeight := (seeds.test i).geometry.sideWeight
  sideWeight_positive := (seeds.test i).geometry.sideWeight_positive
  sideWeight_large := (seeds.test i).geometry.sideWeight_large
  dependency_dominance := (seeds.test i).geometry.dependency_dominance
  sidePower := (seeds.test i).geometry.sidePower
  sidePower_lower := (seeds.test i).geometry.sidePower_lower
  sidePower_upper := (seeds.test i).geometry.sidePower_upper
  epsilon := (seeds.test i).geometry.epsilon
  epsilon_positive := (seeds.test i).geometry.epsilon_positive
  constant := (seeds.test i).geometry.constant
  constant_positive := (seeds.test i).geometry.constant_positive
  bufferPower := (seeds.test i).geometry.bufferPower
  error := (seeds.test i).geometry.error
  jetOrder := (seeds.test i).geometry.jetOrder
  polylogPower := (seeds.test i).geometry.polylogPower
  reference_diverges := (seeds.test i).geometry.reference_diverges
  rate_diverges := (seeds.test i).geometry.rate_diverges
  gap_diverges := (seeds.test i).geometry.gap_diverges
  reference_positive := fun sign j k u hu =>
    (seeds.test i).geometry.reference_positive sign j k u
      (lt_of_le_of_lt (narrow.start_seed i sign j) hu)
  real_rate_bounds := fun sign j k u hu =>
    (seeds.test i).geometry.real_rate_bounds sign j k u
      (lt_of_le_of_lt (narrow.start_seed i sign j) hu)
  real_rate_order := fun sign j k l u hu =>
    (seeds.test i).geometry.real_rate_order sign j k l u
      (lt_of_le_of_lt (narrow.start_seed i sign j) hu)
  real_gap_bounds := fun sign j k l u hu =>
    (seeds.test i).geometry.real_gap_bounds sign j k l u
      (lt_of_le_of_lt (narrow.start_seed i sign j) hu)
  relative_gap_speed := fun sign j k h u hu =>
    (seeds.test i).geometry.relative_gap_speed sign j k h u
      (lt_of_le_of_lt (narrow.start_seed i sign j) hu)
  reference_jet_bounds := fun sign j k r u hr hrj hu =>
    (seeds.test i).geometry.reference_jet_bounds sign j k r u hr hrj
      (lt_of_le_of_lt (narrow.start_seed i sign j) hu)
  gap_jet_bounds := fun sign j k l r u hkl hr hrj hu =>
    (seeds.test i).geometry.gap_jet_bounds sign j k l r u hkl hr hrj
      (lt_of_le_of_lt (narrow.start_seed i sign j) hu)
  second_rate_small := fun sign j k u hu =>
    (seeds.test i).geometry.second_rate_small sign j k u
      (lt_of_le_of_lt (narrow.start_seed i sign j) hu)
  angular_width := fun sign j z hz =>
    (seeds.test i).geometry.angular_width sign j z
      ((raiseStart_domain_sub _ _ (narrow.start_seed i sign j)) hz)
  angular_real := fun sign j k z hj hz =>
    (seeds.test i).geometry.angular_real sign j k z hj
      ((raiseStart_domain_sub _ _ (narrow.start_seed i sign j)) hz)
  angular_imaginary := fun sign j k z hj hz =>
    (seeds.test i).geometry.angular_imaginary sign j k z hj
      ((raiseStart_domain_sub _ _ (narrow.start_seed i sign j)) hz)
  angular_gap := fun sign j k l z hj hkl hz =>
    (seeds.test i).geometry.angular_gap sign j k l z hj hkl
      ((raiseStart_domain_sub _ _ (narrow.start_seed i sign j)) hz)
  angular_speed := fun sign j k z hj hz =>
    (seeds.test i).geometry.angular_speed sign j k z hj
      ((raiseStart_domain_sub _ _ (narrow.start_seed i sign j)) hz)
  vertical_real_speed := fun sign j k z hj hz =>
    (seeds.test i).geometry.vertical_real_speed sign j k z hj
      ((raiseStart_domain_sub _ _ (narrow.start_seed i sign j)) hz)
  horizontal_phase := fun sign j => ((seeds.test i).geometry.horizontal_phase sign j).imp fun _ =>
    Exists.imp fun _ h z hz hU => h z ((raiseStart_domain_sub _ _ (narrow.start_seed i sign j)) hz) hU
  free_path_jets := fun sign j l r z hj hr hz =>
    (seeds.test i).geometry.free_path_jets sign j l r z hj hr
      ((raiseStart_domain_sub _ _ (narrow.start_seed i sign j)) hz)
  collar_width_lower := fun sign j u hu =>
    (seeds.test i).geometry.collar_width_lower sign j u
      (lt_of_le_of_lt (narrow.start_seed i sign j) hu)
  collar_width_upper := fun sign j u hu =>
    (seeds.test i).geometry.collar_width_upper sign j u
      (lt_of_le_of_lt (narrow.start_seed i sign j) hu)
  collar_width_quarter := fun sign j u hu =>
    (seeds.test i).geometry.collar_width_quarter sign j u
      (lt_of_le_of_lt (narrow.start_seed i sign j) hu)
  side_width_lower := fun sign j u hu =>
    (seeds.test i).geometry.side_width_lower sign j u
      (lt_of_le_of_lt (narrow.start_seed i sign j) hu)
  rates_positive := fun sign j u hu =>
    (seeds.test i).geometry.rates_positive sign j u
      (lt_of_le_of_lt (narrow.start_seed i sign j) hu)
  good_equation := fun sign j u hu =>
    (seeds.test i).geometry.good_equation sign j u
      (lt_of_le_of_lt (narrow.start_seed i sign j) hu)
  good_phase := fun sign j u hu =>
    (seeds.test i).geometry.good_phase sign j u
      (lt_of_le_of_lt (narrow.start_seed i sign j) hu)
  sideDefining := (seeds.test i).geometry.sideDefining
  side_equation := fun sign j u hu =>
    (seeds.test i).geometry.side_equation sign j u
      (lt_of_le_of_lt (narrow.start_seed i sign j) hu)
  side_approximation := fun sign j z hz =>
    (seeds.test i).geometry.side_approximation sign j z
      ((raiseStart_domain_sub _ _ (narrow.start_seed i sign j)) hz)
  good_cost := fun sign j z hz =>
    (seeds.test i).geometry.good_cost sign j z
      ((raiseStart_collar_sub _ _ (narrow.start_seed i sign j)) hz)
  retained_buffer := fun sign j k z hj hz =>
    (seeds.test i).geometry.retained_buffer sign j k z hj
      ((raiseStart_domain_sub _ _ (narrow.start_seed i sign j)) hz)
  side_buffer := fun sign j z hz =>
    (seeds.test i).geometry.side_buffer sign j z
      ((raiseStart_fringe_sub _ _ (narrow.start_seed i sign j)) hz)
  later_ratio := fun sign j k l z hj hkl hz =>
    (seeds.test i).geometry.later_ratio sign j k l z hj hkl
      ((raiseStart_fringe_sub _ _ (narrow.start_seed i sign j)) hz)
  later_join_cost := fun sign j k z hj hz =>
    (seeds.test i).geometry.later_join_cost sign j k z hj
      ((raiseStart_collar_sub _ _ (narrow.start_seed i sign j)) hz)
  exceptional_speed_bound := fun sign j h z hz =>
    (seeds.test i).geometry.exceptional_speed_bound sign j h z
      ((raiseStart_domain_sub _ _ (narrow.start_seed i sign j)) hz)
  exceptional_large_speed := fun sign j h u hstart hconst =>
    have hu' : ((seeds.test i).geometry.room sign j).start < u :=
      lt_of_le_of_lt (narrow.start_seed i sign j) hstart
    (seeds.test i).geometry.exceptional_large_speed sign j h u hu' hconst
  entering_boundary := fun sign j h u hu =>
    (seeds.test i).geometry.entering_boundary sign j h u
      (lt_of_le_of_lt (narrowedCommonStart_ge plan D compat seeds Qeval inputs narrow i) hu)
  contours_nested := fun sign j h u hu =>
    (seeds.test i).geometry.contours_nested sign j h u
      (lt_of_le_of_lt (narrowedCommonStart_ge plan D compat seeds Qeval inputs narrow i) hu)
  inward_positive := fun sign j z hz hside =>
    (seeds.test i).geometry.inward_positive sign j z
      ((raiseStart_domain_sub _ _ (narrow.start_seed i sign j)) hz) hside
  inward_buffer := fun sign j z hz hside =>
    (seeds.test i).geometry.inward_buffer sign j z
      ((raiseStart_domain_sub _ _ (narrow.start_seed i sign j)) hz) hside
  entering_overlap := fun sign j h => by
    intro z hz
    obtain ⟨hzdom, hcond⟩ := hz
    have hzseed : z ∈ ((seeds.test i).geometry.room sign ⟨j.val - 1, by omega⟩).domain :=
      raiseStart_domain_sub _ _
        (narrow.start_seed i sign ⟨j.val - 1, by omega⟩) hzdom
    have hzcol : z ∈ ((seeds.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar :=
      ⟨hzseed, hcond⟩
    have hzroom := (seeds.test i).geometry.entering_overlap sign j h hzcol
    obtain ⟨hreS, hloJ, hhiJ⟩ := hzroom
    obtain ⟨hreN, hloN, hhiN⟩ := hzdom
    exact ⟨hreN, hloJ, hhiJ⟩
  fringe_overlap := fun sign j h => by
    intro z hz
    obtain ⟨hzdom, hcond⟩ := hz
    have hzGdom : z ∈ ((seeds.test i).geometry.room sign j).domain :=
      raiseStart_domain_sub _ _ _ hzdom
    have hzseed : z ∈ ((seeds.test i).geometry.room sign j).fringe :=
      ⟨hzGdom, hcond⟩
    have hzroom := (seeds.test i).geometry.fringe_overlap sign j h hzseed
    obtain ⟨hreS, hloJ, hhiJ⟩ := hzroom
    obtain ⟨hreN, hloN, hhiN⟩ := hzdom
    exact ⟨hreN, hloJ, hhiJ⟩
  first_lower := fun j hj sign u hu =>
    (seeds.test i).geometry.first_lower j hj sign u
      (lt_of_le_of_lt (narrowedCommonStart_ge plan D compat seeds Qeval inputs narrow i) hu)
  root_ray := fun j hj sign u hu => by
    have huseed : ((seeds.test i).geometry.room sign j).start < u :=
      lt_of_le_of_lt (narrow.start_seed i sign j) hu
    have hzseed := (seeds.test i).geometry.root_ray j hj sign u huseed
    obtain ⟨hreS, hlo, hhi⟩ := hzseed
    exact ⟨hu, hlo, hhi⟩

/-- Narrowed test: seed data with rooms start-raised (same path, ordinary,
anchor, determination and contours). -/
def narrowedTest (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) : PacketTest F n b (plan R).working where
  path := (seeds.test i).path
  ordinary := (seeds.test i).ordinary
  workingAnchor := (seeds.test i).workingAnchor
  working_anchor_after_tuning := (seeds.test i).working_anchor_after_tuning
  geometry := narrowedGeometry plan D compat seeds Qeval inputs narrow i
  geometry_order := (seeds.test i).geometry_order
  side_weight_guard := (seeds.test i).side_weight_guard
  join_epsilon_guard := (seeds.test i).join_epsilon_guard
  full_ordinary_range := fun sign j z hz =>
    (seeds.test i).full_ordinary_range sign j z
      ((raiseStart_domain_sub _ _ (narrow.start_seed i sign j)) hz)
  backstep_room := (seeds.test i).backstep_room
  path_backstep := (seeds.test i).path_backstep
  geometry_backstep := narrow.start_guard i

/-- Narrowed controlled family: seed data with start-raised rooms and the
common threshold (seed shapes, dominating values). All uniform data is
reused verbatim; room inclusions supply the domain transports. -/
def narrowedFamily (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs) :
    ControlledPacketTests F b (plan R).working ι where
  test := narrowedTest plan D compat seeds Qeval inputs narrow
  ordinary_forward_strip := fun i z hz hw => by
    have hm : 0 < m := by
      have h := (seeds.test i).path.smallest_last
      omega
    have hle : (seeds.test i).geometry.commonStart ≤ narrow.start i := by
      rw [← (seeds.test i).geometry.common_start true ⟨0, hm⟩]
      exact narrow.start_seed i true ⟨0, hm⟩
    exact seeds.ordinary_forward_strip i z (lt_of_le_of_lt hle hz) hw
  ordinary_room_width := fun i sign j z hz =>
    seeds.ordinary_room_width i sign j z
      ((raiseStart_domain_sub _ _ (narrow.start_seed i sign j)) hz)
  anchorFloor := seeds.anchorFloor
  anchor_floor := seeds.anchor_floor
  startFloor := (domainRestrictionAngularControls seeds.test
    (narrowedTest plan D compat seeds Qeval inputs narrow) seeds.angularControls
    (fun _ => rfl) (fun i sign j => raiseStart_domain_sub _ _ (narrow.start_seed i sign j))
    seeds.polylogBound (fun i => seeds.polylog_bound i)
    seeds.bufferBound (fun i => seeds.buffer_bound i)).startFloor
  start_floor := (domainRestrictionAngularControls seeds.test
    (narrowedTest plan D compat seeds Qeval inputs narrow) seeds.angularControls
    (fun _ => rfl) (fun i sign j => raiseStart_domain_sub _ _ (narrow.start_seed i sign j))
    seeds.polylogBound (fun i => seeds.polylog_bound i)
    seeds.bufferBound (fun i => seeds.buffer_bound i)).start_floor
  polylogBound := (domainRestrictionAngularControls seeds.test
    (narrowedTest plan D compat seeds Qeval inputs narrow) seeds.angularControls
    (fun _ => rfl) (fun i sign j => raiseStart_domain_sub _ _ (narrow.start_seed i sign j))
    seeds.polylogBound (fun i => seeds.polylog_bound i)
    seeds.bufferBound (fun i => seeds.buffer_bound i)).polylogBound
  polylog_bound := (domainRestrictionAngularControls seeds.test
    (narrowedTest plan D compat seeds Qeval inputs narrow) seeds.angularControls
    (fun _ => rfl) (fun i sign j => raiseStart_domain_sub _ _ (narrow.start_seed i sign j))
    seeds.polylogBound (fun i => seeds.polylog_bound i)
    seeds.bufferBound (fun i => seeds.buffer_bound i)).polylog_bound
  bufferBound := seeds.bufferBound
  buffer_bound := seeds.buffer_bound
  free_rules := seeds.free_rules
  cap_control := seeds.cap_control
  commonBound := seeds.commonBound
  commonBound_positive := seeds.commonBound_positive
  smallJets := seeds.smallJets
  threshold := commonThreshold plan D compat seeds Qeval inputs
  logarithm_comparisons := fun j => by
    obtain ⟨s, hs, hs1⟩ := seeds.logarithm_comparisons j
    exact ⟨(s.1, s.2 + thresholdDomMargin plan D compat seeds Qeval inputs),
      List.mem_map.mpr ⟨s, hs, rfl⟩, hs1⟩
  speed_comparisons := fun j => by
    obtain ⟨s, hs, hs1⟩ := seeds.speed_comparisons j
    exact ⟨(s.1, s.2 + thresholdDomMargin plan D compat seeds Qeval inputs),
      List.mem_map.mpr ⟨s, hs, rfl⟩, hs1⟩
  gap_comparisons := fun i j hij => by
    obtain ⟨s, hs, hs1⟩ := seeds.gap_comparisons i j hij
    exact ⟨(s.1, s.2 + thresholdDomMargin plan D compat seeds Qeval inputs),
      List.mem_map.mpr ⟨s, hs, rfl⟩, hs1⟩
  speed_gap_comparisons := fun i j hij => by
    obtain ⟨s, hs, hs1⟩ := seeds.speed_gap_comparisons i j hij
    exact ⟨(s.1, s.2 + thresholdDomMargin plan D compat seeds Qeval inputs),
      List.mem_map.mpr ⟨s, hs, rfl⟩, hs1⟩
  comparisons_diverge := fun i e he => by
    have hmap : e ∈ seeds.threshold.comparisons.map
        (fun t => (t.1, t.2 + thresholdDomMargin plan D compat seeds Qeval inputs)) := he
    obtain ⟨s, hs, hfe⟩ := List.mem_map.mp hmap
    have heq : s.1 = e.1 := by rw [← hfe]
    have hT := seeds.comparisons_diverge i s hs
    rw [← heq]
    exact hT
  ordinary_jet_bound := fun i j a ha u hu =>
    seeds.ordinary_jet_bound i j a ha u hu
  positive_jet_small := seeds.positive_jet_small
  backgroundControl := seeds.backgroundControl
  background_domain := fun i sign j l z hz =>
    seeds.background_domain i sign j l
      ⟨raiseStart_domain_sub _ _ (narrow.start_seed i sign j) hz.1, hz.2⟩
  background_value := fun i sign j l z hz =>
    seeds.background_value i sign j l
      ((raiseStart_domain_sub _ _ (narrow.start_seed i sign j)) hz)
  background_reference := fun i sign j l u =>
    seeds.background_reference i sign j l u
  background_bound := fun i sign j l =>
    seeds.background_bound i sign j l
  geometry_bound := fun i =>
    seeds.geometry_bound i
  geometry_error := seeds.geometry_error
  geometry_error_bound := fun i u =>
    seeds.geometry_error_bound i u
  individual_return := fun W hW hb i =>
    seeds.individual_return W hW hb i
  ordinary_room_growth := OrdinaryRoomGrowth.of_sub_rooms seeds.ordinary_room_growth
    (narrowedTest plan D compat seeds Qeval inputs narrow) (fun _ => rfl) (fun _ => rfl)
    (fun _ => HEq.rfl) (fun i sign j _ hz => raiseStart_domain_sub _ _ (narrow.start_seed i sign j) hz)
    (commonThreshold plan D compat seeds Qeval inputs)
    (fun i u h => commonThreshold_ready_seed plan D compat seeds Qeval inputs i u h) (fun _ => le_rfl)
  ordinary_room_drift := OrdinaryRoomDrift.of_sub_rooms seeds.ordinary_room_drift
    (narrowedTest plan D compat seeds Qeval inputs narrow) id (fun _ => rfl) (fun _ => rfl)
    (fun i sign j _ hz => raiseStart_domain_sub _ _ (narrow.start_seed i sign j) hz)
    (fun _ => le_rfl)
  ordinary_derivative_taylor := seeds.ordinary_derivative_taylor.restrict id
    (fun _ => rfl) (fun _ => rfl)
    (fun i sign j _ hz => raiseStart_domain_sub _ _ (narrow.start_seed i sign j) hz) le_rfl

/-- Q evaluations on the narrowed tests: raw domains, lifts, background raw
data and cutoffs reused verbatim (inputs agree definitionally); backgrounds
and logarithms restricted to the raised rooms; room inclusions supply the
coverage obligations. -/
def narrowedQEval (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) :
    PacketEvaluation (polyPacketCore A p)
      (narrowedTest plan D compat seeds Qeval inputs narrow i) where
  domain := fun sign α => (Qeval i).domain sign α
  domain_open := fun sign α => (Qeval i).domain_open sign α
  raw := fun sign α => (Qeval i).raw sign α
  coverageThreshold := (Qeval i).coverageThreshold
  coverage_ready := (Qeval i).coverage_ready
  requested_band := fun sign j α hlab z hz =>
    (Qeval i).requested_band sign j α hlab
      ⟨⟨raiseStart_domain_sub _ _ (narrow.start_seed i sign j) hz.1.1, hz.1.2⟩, hz.2⟩
  lift := fun sign j => (Qeval i).lift sign j
  root_lifts := (Qeval i).root_lifts
  raw_lift := fun sign j α => (Qeval i).raw_lift sign j α
  background := fun sign j l => liftedEvaluation_restrict
    ((Qeval i).background sign j l)
    (raiseStart_domain_sub _ _ (narrow.start_seed i sign j))
  logarithm := fun sign j l => liftedEvaluation_restrict
    ((Qeval i).logarithm sign j l)
    (raiseStart_domain_sub _ _ (narrow.start_seed i sign j))
  background_lift := fun sign j l => (Qeval i).background_lift sign j l
  logarithm_lift := fun sign j l => (Qeval i).logarithm_lift sign j l
  background_identity := fun sign j l z hz => (Qeval i).background_identity sign j l z
    ((raiseStart_domain_sub _ _ (narrow.start_seed i sign j)) hz)
  logarithm_identity := fun sign j l z hz => (Qeval i).logarithm_identity sign j l z
    ((raiseStart_domain_sub _ _ (narrow.start_seed i sign j)) hz)
  backgroundRawDomain := fun l sign α => (Qeval i).backgroundRawDomain l sign α
  backgroundRawDomain_open := fun l sign α => (Qeval i).backgroundRawDomain_open l sign α
  backgroundRaw := fun l sign α => (Qeval i).backgroundRaw l sign α
  backgroundRaw_lift := fun l sign j α => (Qeval i).backgroundRaw_lift l sign j α
  terminalLift := (Qeval i).terminalLift
  raw_terminal_lift := (Qeval i).raw_terminal_lift
  backgroundRaw_terminal_lift := (Qeval i).backgroundRaw_terminal_lift
  background_zero_prefix := fun l sign j =>
    (raiseStart_domain_sub _ _ (narrow.start_seed i sign j)).trans
      ((Qeval i).background_zero_prefix l sign j)
  background_zero_value := fun l sign j word z hz =>
    (Qeval i).background_zero_value l sign j word z
      ((raiseStart_domain_sub _ _ (narrow.start_seed i sign j)) hz)
  requested_domains := fun u hu ho => by
    have old := (Qeval i).requested_domains u hu ho
    have sub : ∀ r, (narrowedTest plan D compat seeds Qeval inputs narrow i).ownerRegion
        u.sign u.owner r ⊆ (seeds.test i).ownerRegion u.sign u.owner r := by
      intro r z hz
      cases r with
      | band => exact ⟨raiseStart_domain_sub _ _ (narrow.start_seed i u.sign u.owner) hz.1, hz.2⟩
      | collar => exact raiseStart_collar_sub _ _ (narrow.start_seed i u.sign u.owner) hz
      | fringe => exact raiseStart_fringe_sub _ _ (narrow.start_seed i u.sign u.owner) hz
    cases hn : u.backgroundNode <;> simp only [hn] at old ⊢ <;>
      exact fun _ hz => old ⟨sub u.region hz.1, hz.2⟩
  cutoffDomain := fun c => (Qeval i).cutoffDomain c
  cutoff := fun c => (Qeval i).cutoff c

/-- Reindex a lifted evaluation along a propositional input equality
(paths and ordinary values agree across narrowings by `SameInputs`). -/
def liftedEvaluation_inputTransport {Tag : Type} {d : ℕ}
    {g : LiftedFunction Tag d} {D : Set ℂ} {I I' : ℂ → ComplexSpace d}
    (h : I = I') (E : LiftedEvaluation g D I) :
    LiftedEvaluation g D I' where
  lift := E.lift
  jet := E.jet
  locally_represented := by subst h; exact E.locally_represented

/-- Narrowed inputs coincide definitionally with transported inputs
(both reuse the seed path and ordinary value verbatim). -/
theorem narrowedInput_transported_eq_C (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) :
    (narrowedTest plan D compat seeds Qeval inputs narrow i).input
      = ((transportedCFamily plan D compat seeds).test i).input := rfl

/-- Narrowed inputs coincide definitionally with transported tuple inputs. -/
theorem narrowedInput_transported_eq_in (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (k : Fin s) (i : ι) :
    (narrowedTest plan D compat seeds Qeval inputs narrow i).input
      = ((transportedInputFamily plan D compat seeds k).test i).input := rfl

/-- Narrowed inputs agree with ambient-response inputs (via `SameInputs`). -/
theorem narrowedInput_eq_C (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) :
    (narrowedTest plan D compat seeds Qeval inputs narrow i).input
      = ((inputs.respC.family.test i).input) := by
  rw [narrowedInput_transported_eq_C plan D compat seeds Qeval inputs narrow i]
  have h := inputs.respC.same_inputs i
  obtain ⟨hfree, _, _, _, _, hord⟩ := h
  funext z
  simp only [PacketTest.input, hfree, hord]

/-- Narrowed inputs agree with tuple-response inputs (via `SameInputs`). -/
theorem narrowedInput_eq_in (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (k : Fin s) (i : ι) :
    (narrowedTest plan D compat seeds Qeval inputs narrow i).input
      = (((inputs.respIn k).family.test i).input) := by
  rw [narrowedInput_transported_eq_in plan D compat seeds Qeval inputs narrow k i]
  have h := (inputs.respIn k).same_inputs i
  obtain ⟨hfree, _, _, _, _, hord⟩ := h
  funext z
  simp only [PacketTest.input, hfree, hord]

/-- Ambient-response raws on narrowed inputs (domains unchanged). -/
def narrowedInputRawC (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) (sign : Bool) (α : PacketLabel m) :
    LiftedEvaluation (C.raw sign α)
      (((inputs.respC.evaluation i).domain sign α))
      (narrowedTest plan D compat seeds Qeval inputs narrow i).input :=
  liftedEvaluation_inputTransport
    (narrowedInput_eq_C plan D compat seeds Qeval inputs narrow i).symm
    ((inputs.respC.evaluation i).raw sign α)

/-- Tuple-response raws on narrowed inputs (domains unchanged). -/
def narrowedInputRawIn (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (k : Fin s) (i : ι) (sign : Bool) (α : PacketLabel m) :
    LiftedEvaluation ((A.core k).raw sign α)
      ((((inputs.respIn k).evaluation i).domain sign α))
      (narrowedTest plan D compat seeds Qeval inputs narrow i).input :=
  liftedEvaluation_inputTransport
    (narrowedInput_eq_in plan D compat seeds Qeval inputs narrow k i).symm
    (((inputs.respIn k).evaluation i).raw sign α)

/-- Narrowed tests share inputs with seeds (path and ordinary reused). -/
theorem narrowedResponse_sameInputs (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) :
    (seeds.test i).SameInputs
      ((narrowedFamily plan D compat seeds Qeval inputs narrow).test i) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Narrowed rooms lie inside seed rooms. -/
theorem narrowedResponse_domainSubset (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) (sign : Bool) (j : Fin m) :
    (((narrowedFamily plan D compat seeds Qeval inputs narrow).test i).geometry.room
      sign j).domain
      ⊆ (((seeds.test i).geometry.room sign j).domain) :=
  raiseStart_domain_sub _ _ (narrow.start_seed i sign j)

/-- Narrowed tests reuse side weights, powers and epsilons. -/
theorem narrowedResponse_sideWeight (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) :
    (((narrowedFamily plan D compat seeds Qeval inputs narrow).test i).geometry.sideWeight
      = (seeds.test i).geometry.sideWeight) := rfl

theorem narrowedResponse_sidePower (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) :
    (((narrowedFamily plan D compat seeds Qeval inputs narrow).test i).geometry.sidePower
      = (seeds.test i).geometry.sidePower) := rfl

theorem narrowedResponse_epsilon (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) (j : Fin m) :
    (((narrowedFamily plan D compat seeds Qeval inputs narrow).test i).geometry.epsilon j
      = (seeds.test i).geometry.epsilon j) := rfl

/-- Common-threshold shapes come from seed shapes (dominating values). -/
theorem commonThreshold_mem_seed (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (e : RateExpression m × ℝ)
    (he : e ∈ (commonThreshold plan D compat seeds Qeval inputs).comparisons) :
    ∃ t ∈ seeds.threshold.comparisons, e.1 = t.1 := by
  have hmap : e ∈ seeds.threshold.comparisons.map
      (fun t => (t.1, t.2 + thresholdDomMargin plan D compat seeds Qeval inputs)) := he
  obtain ⟨s, hs, hfe⟩ := List.mem_map.mp hmap
  exact ⟨s, hs, by rw [← hfe]⟩

/-- Seed shapes appear in the common threshold (raised values). -/
theorem seed_mem_commonThreshold (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (e : RateExpression m × ℝ)
    (he : e ∈ seeds.threshold.comparisons) :
    ∃ t ∈ (commonThreshold plan D compat seeds Qeval inputs).comparisons,
      e.1 = t.1 :=
  ⟨(e.1, e.2 + thresholdDomMargin plan D compat seeds Qeval inputs),
    List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩

/-- Narrowed contours agree with seed contours (kept verbatim). -/
theorem narrowedResponse_contours (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) (sign : Bool) (j : Fin m) (u : ℝ) (_hu1 :
      (((narrowedFamily plan D compat seeds Qeval inputs narrow).test i).geometry.room
        sign j).start < u) (_hu2 :
      (((seeds.test i).geometry.room sign j).start < u)) :
    (((narrowedFamily plan D compat seeds Qeval inputs narrow).test i).geometry.room
      sign j).good u
      = ((seeds.test i).geometry.room sign j).good u ∧
    (((narrowedFamily plan D compat seeds Qeval inputs narrow).test i).geometry.room
      sign j).side u
      = ((seeds.test i).geometry.room sign j).side u :=
  ⟨rfl, rfl⟩

/-- Narrowed side-defining data agrees with seeds (kept verbatim). -/
theorem narrowedResponse_sideDefining (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (_hz : z ∈
      (((narrowedFamily plan D compat seeds Qeval inputs narrow).test i).geometry.room
        sign j).domain) :
    (((narrowedFamily plan D compat seeds Qeval inputs narrow).test i).geometry.sideDefining
      sign j z
      = (seeds.test i).geometry.sideDefining sign j z) := rfl

/-- Ready real points past the backstep bar lie in narrowed band-0 rooms
(`root_ray` plus the shared-start guard; readiness is not needed). -/
theorem narrowedResponse_forwardRay (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) (u : ℝ)
    (hle : (seeds.test i).workingAnchor - (plan R).working.backstep < u)
    (_hread : (commonThreshold plan D compat seeds Qeval inputs).Ready
      (seeds.test i).path u)
    (sign : Bool) :
    (u : ℂ) ∈ (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
      sign C.firstBand).domain) := by
  have hS : narrow.start i < u := (narrow.start_guard i).trans_lt hle
  have hseed : ((seeds.test i).geometry.room sign C.firstBand).start < u :=
    lt_of_le_of_lt (narrow.start_seed i sign C.firstBand) hS
  obtain ⟨_, hlo, hhi⟩ :=
    (seeds.test i).geometry.root_ray C.firstBand C.firstBand_zero sign u hseed
  exact ⟨hS, hlo, hhi⟩

/-- Pointwise affine Q raw bound: per-entry response bounds plus
determination comparison combine (via `polyInputLogBound_combine`) into a
uniform input bound, which the scoped induction turns into a Q log bound,
affine in the Q-scale by `polyRawLogBound_affine`. Label/fiber/lift/qEval
coverage enters only through the explicit premises. -/
theorem narrowedQRaw_affineBound (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) (sign : Bool) (j : Fin m) (α : PacketLabel m)
    (w : List (ComplexDerivativeSlot (n + k)))
    (E_domain : Fin s → Bool → PacketLabel m → Set ℂ)
    (E : ∀ (jj : Fin s) (sign' : Bool) (α' : PacketLabel m),
      LiftedEvaluation ((A.core jj).raw sign' α')
        (E_domain jj sign' α')
        (narrowedTest plan D compat seeds Qeval inputs narrow i).input)
    (L : Tag)
    (hL : ∀ (jj : Fin s) (sign' : Bool) (α' : PacketLabel m),
      (E jj sign' α').lift = L)
    (K : ℕ) (hw : w.length ≤ K)
    (Nf : ℝ) (hNf0 : 0 ≤ Nf)
    (hFiber : ∀ (A' B' : RawCoefficientFamily Tag m n k b) (sign : Bool)
      (d : Fin (m + 1)) (μ : Space d.val),
      ((rawProductFiberFinset A' B' sign d μ).card : ℝ) ≤ Nf)
    (z : ℂ)
    (hz : z ∈ qEvalDomain E_domain)
    (hzNarr : z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
      sign j).domain)
    (S : ℝ)
    (hSdef : S = ((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination
        sign j).scale j z).re))
    (C Iscale exc : Fin s → ℝ)
    (hC : ∀ jj, 0 ≤ C jj)
    (hResp : ∀ (jj : Fin s) (sign' : Bool) (α' : PacketLabel m)
      (u : List (ComplexDerivativeSlot (n + k))),
      u.Sublist w →
        logPlusNorm ((E jj sign' α').jet u z)
          ≤ C jj * Iscale jj + C jj * exc jj)
    (hdet : ∀ jj, Iscale jj ≤ (inputs.detIn jj).K₁ * S + (inputs.detIn jj).K₂)
    (p : PacketPolynomial s) :
    logPlusNorm ((polyRawFamily_evalAux p E_domain E L hL sign α).1.jet w z)
      ≤ polyRawLogCoeff₁ (∑ kk, |C kk * (inputs.detIn kk).K₁|) Nf
          ((2 ^ K : ℕ) : ℝ) p * S
        + polyRawLogCoeff₀ (∑ kk, |C kk * (inputs.detIn kk).K₁|)
            (∑ kk, |C kk * (inputs.detIn kk).K₂ + C kk * exc kk|) Nf
            ((2 ^ K : ℕ) : ℝ) p := by
  have hSmem : z ∈ ((seeds.test i).geometry.room sign j).domain :=
    raiseStart_domain_sub _ _ (narrow.start_seed i sign j) hzNarr
  have hS1 : 1 ≤ S := by
    rw [hSdef]
    exact narrow.scale_ge i sign j z hSmem
  have hS : 0 ≤ S := by linarith
  have hfold : ∀ jj, C jj * Iscale jj + C jj * exc jj ≤
      (C jj * (inputs.detIn jj).K₁) * S
        + (C jj * (inputs.detIn jj).K₂ + C jj * exc jj) := by
    intro jj
    have hd := hdet jj
    have hc := hC jj
    have hmul := mul_le_mul_of_nonneg_left hd hc
    have heq : C jj * ((inputs.detIn jj).K₁ * S + (inputs.detIn jj).K₂)
        = (C jj * (inputs.detIn jj).K₁) * S
          + C jj * (inputs.detIn jj).K₂ := by ring
    rw [heq] at hmul
    linarith
  have hcomb := polyInputLogBound_combine
    (fun jj => C jj * (inputs.detIn jj).K₁)
    (fun jj => C jj * (inputs.detIn jj).K₂ + C jj * exc jj)
    S hS (fun jj => C jj * Iscale jj + C jj * exc jj)
    (fun jj => hfold jj)
  have hBin : ∀ (jj : Fin s) (sign' : Bool) (α' : PacketLabel m)
      (u : List (ComplexDerivativeSlot (n + k))),
      u.Sublist w → logPlusNorm ((E jj sign' α').jet u z)
        ≤ (∑ kk, |C kk * (inputs.detIn kk).K₁|) * S
          + ∑ kk, |C kk * (inputs.detIn kk).K₂ + C kk * exc kk| := by
    intro jj s a u hsub
    exact (hResp jj s a u hsub).trans (hcomb jj)
  have hBin0 : 0 ≤ (∑ kk, |C kk * (inputs.detIn kk).K₁|) * S
      + ∑ kk, |C kk * (inputs.detIn kk).K₂ + C kk * exc kk| :=
    add_nonneg (mul_nonneg (Finset.sum_nonneg (fun kk _ => abs_nonneg _)) hS)
      (Finset.sum_nonneg (fun kk _ => abs_nonneg _))
  have hNs0 : (0 : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := Nat.cast_nonneg _
  have hQ := polyRawFamily_jet_logLe_scoped E_domain E L hL
    ((∑ kk, |C kk * (inputs.detIn kk).K₁|) * S
      + ∑ kk, |C kk * (inputs.detIn kk).K₂ + C kk * exc kk|)
    Nf K hBin0 hNf0 hFiber z hz w hBin p sign α w
    (List.Sublist.refl w) hw
  have haff := polyRawLogBound_affine
    ((∑ kk, |C kk * (inputs.detIn kk).K₁|) * S
      + ∑ kk, |C kk * (inputs.detIn kk).K₂ + C kk * exc kk|)
    (∑ kk, |C kk * (inputs.detIn kk).K₁|)
    (∑ kk, |C kk * (inputs.detIn kk).K₂ + C kk * exc kk|)
    Nf ((2 ^ K : ℕ) : ℝ) S hNf0 hNs0 le_rfl p
  exact hQ.trans haff

/-- Hybrid Q evaluation on narrowed tests: evalAux-built raws (for transfer
bounds) with seed-restricted backgrounds, logarithms and cutoffs (for
determination identities and cutoff overlap). Coverage obligations are
explicit premises, discharged at assembly. -/
def hybridQEval (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι)
    (E_domain : Fin s → Bool → PacketLabel m → Set ℂ)
    (E : ∀ (jj : Fin s) (sign' : Bool) (α' : PacketLabel m),
      LiftedEvaluation ((A.core jj).raw sign' α')
        (E_domain jj sign' α')
        (narrowedTest plan D compat seeds Qeval inputs narrow i).input)
    (L : Tag)
    (hL : ∀ (jj : Fin s) (sign' : Bool) (α' : PacketLabel m),
      (E jj sign' α').lift = L)
    (QD : Bool → PacketLabel m → Set ℂ)
    (hQDopen : ∀ sign α, IsOpen (QD sign α))
    (hQDsub : ∀ sign α, QD sign α ⊆ qEvalDomain E_domain)
    (hQDband : ∀ sign (j : Fin m) (α : Space j.val),
      (sign, ⟨j.castSucc, α⟩) ∈ (plan R).working.labels →
        (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          sign j).domain ⊆ QD sign ⟨j.castSucc, α⟩))
    (hQDuses : ∀ u ∈ (plan R).working.domainUses,
      let region := match u.region with
        | .band => (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          u.sign u.owner).domain)
        | .collar => (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          u.sign u.owner).collar)
        | .fringe => (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          u.sign u.owner).fringe)
      match u.backgroundNode with
      | none => region ⊆ QD u.sign u.label
      | some l => region ⊆ (narrowedQEval plan D compat seeds Qeval inputs narrow i).backgroundRawDomain
          l u.sign u.label)
    (hLQ : ∀ sign j, L = (Qeval i).lift sign j)
    (hLQt : ∀ sign, L = (Qeval i).terminalLift sign) :
    PacketEvaluation (polyPacketCore A p)
      (narrowedTest plan D compat seeds Qeval inputs narrow i) where
  domain := QD
  domain_open := hQDopen
  raw := fun sign α => liftedEvaluation_restrict
    ((polyRawFamily_evalAux p E_domain E L hL sign α).1) (hQDsub sign α)
  coverageThreshold := ⟨[]⟩
  coverage_ready := Eventually.of_forall fun _ _ he => by cases he
  requested_band := fun sign j α hl _ hz => hQDband sign j α hl hz.1.1
  lift := fun sign j => (Qeval i).lift sign j
  root_lifts := (Qeval i).root_lifts
  raw_lift := fun sign j α =>
    ((polyRawFamily_evalAux p E_domain E L hL sign ⟨j.castSucc, α⟩).2.trans
      (hLQ sign j))
  background := fun sign j l =>
    (narrowedQEval plan D compat seeds Qeval inputs narrow i).background sign j l
  logarithm := fun sign j l =>
    (narrowedQEval plan D compat seeds Qeval inputs narrow i).logarithm sign j l
  background_lift := fun sign j l =>
    (narrowedQEval plan D compat seeds Qeval inputs narrow i).background_lift sign j l
  logarithm_lift := fun sign j l =>
    (narrowedQEval plan D compat seeds Qeval inputs narrow i).logarithm_lift sign j l
  background_identity := fun sign j l =>
    (narrowedQEval plan D compat seeds Qeval inputs narrow i).background_identity sign j l
  logarithm_identity := fun sign j l =>
    (narrowedQEval plan D compat seeds Qeval inputs narrow i).logarithm_identity sign j l
  backgroundRawDomain := fun l sign α =>
    (narrowedQEval plan D compat seeds Qeval inputs narrow i).backgroundRawDomain l sign α
  backgroundRawDomain_open := fun l sign α =>
    (narrowedQEval plan D compat seeds Qeval inputs narrow i).backgroundRawDomain_open l sign α
  backgroundRaw := fun l sign α =>
    (narrowedQEval plan D compat seeds Qeval inputs narrow i).backgroundRaw l sign α
  backgroundRaw_lift := fun l sign j α =>
    (narrowedQEval plan D compat seeds Qeval inputs narrow i).backgroundRaw_lift l sign j α
  terminalLift := fun _ => L
  raw_terminal_lift := fun sign ν =>
    (polyRawFamily_evalAux p E_domain E L hL sign (PacketLabel.leaf m ν)).2
  backgroundRaw_terminal_lift := fun l sign ν =>
    ((narrowedQEval plan D compat seeds Qeval inputs narrow i).backgroundRaw_terminal_lift
      l sign ν).trans (hLQt sign).symm
  background_zero_prefix := fun l sign j =>
    (narrowedQEval plan D compat seeds Qeval inputs narrow i).background_zero_prefix l sign j
  background_zero_value := fun l sign j =>
    (narrowedQEval plan D compat seeds Qeval inputs narrow i).background_zero_value l sign j
  requested_domains := by
    intro u hu
    have h := hQDuses u hu
    cases hn : u.backgroundNode <;> simp only [hn] at h ⊢
    all_goals
      intro _ z hz
      apply h
      have hr := hz.1
      cases he : u.region <;> rw [he] at hr <;> first | exact hr | exact hr.1
  cutoffDomain := fun c =>
    (narrowedQEval plan D compat seeds Qeval inputs narrow i).cutoffDomain c
  cutoff := fun c =>
    (narrowedQEval plan D compat seeds Qeval inputs narrow i).cutoff c

/-- Hybrid lifts agree with seed lifts (by construction). -/
theorem hybridQEval_lifts (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι)
    (E_domain : Fin s → Bool → PacketLabel m → Set ℂ)
    (E : ∀ (jj : Fin s) (sign' : Bool) (α' : PacketLabel m),
      LiftedEvaluation ((A.core jj).raw sign' α')
        (E_domain jj sign' α')
        (narrowedTest plan D compat seeds Qeval inputs narrow i).input)
    (L : Tag)
    (hL : ∀ (jj : Fin s) (sign' : Bool) (α' : PacketLabel m),
      (E jj sign' α').lift = L)
    (QD : Bool → PacketLabel m → Set ℂ)
    (hQDopen : ∀ sign α, IsOpen (QD sign α))
    (hQDsub : ∀ sign α, QD sign α ⊆ qEvalDomain E_domain)
    (hQDband : ∀ sign (j : Fin m) (α : Space j.val),
      (sign, ⟨j.castSucc, α⟩) ∈ (plan R).working.labels →
        (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          sign j).domain ⊆ QD sign ⟨j.castSucc, α⟩))
    (hQDuses : ∀ u ∈ (plan R).working.domainUses,
      let region := match u.region with
        | .band => (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          u.sign u.owner).domain)
        | .collar => (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          u.sign u.owner).collar)
        | .fringe => (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          u.sign u.owner).fringe)
      match u.backgroundNode with
      | none => region ⊆ QD u.sign u.label
      | some l => region ⊆ (narrowedQEval plan D compat seeds Qeval inputs narrow i).backgroundRawDomain
          l u.sign u.label)
    (hLQ : ∀ sign j, L = (Qeval i).lift sign j)
    (hLQt : ∀ sign, L = (Qeval i).terminalLift sign)
    (sign : Bool) (j : Fin m) :
    ((hybridQEval plan D compat seeds Qeval inputs narrow i E_domain E L hL QD
      hQDopen hQDsub hQDband hQDuses hLQ hLQt).lift sign j
      = (Qeval i).lift sign j) := rfl

/-- Hybrid cutoff jets agree with seed cutoff jets (same jets). -/
theorem hybridQEval_cutoffOverlap (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι)
    (E_domain : Fin s → Bool → PacketLabel m → Set ℂ)
    (E : ∀ (jj : Fin s) (sign' : Bool) (α' : PacketLabel m),
      LiftedEvaluation ((A.core jj).raw sign' α')
        (E_domain jj sign' α')
        (narrowedTest plan D compat seeds Qeval inputs narrow i).input)
    (L : Tag)
    (hL : ∀ (jj : Fin s) (sign' : Bool) (α' : PacketLabel m),
      (E jj sign' α').lift = L)
    (QD : Bool → PacketLabel m → Set ℂ)
    (hQDopen : ∀ sign α, IsOpen (QD sign α))
    (hQDsub : ∀ sign α, QD sign α ⊆ qEvalDomain E_domain)
    (hQDband : ∀ sign (j : Fin m) (α : Space j.val),
      (sign, ⟨j.castSucc, α⟩) ∈ (plan R).working.labels →
        (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          sign j).domain ⊆ QD sign ⟨j.castSucc, α⟩))
    (hQDuses : ∀ u ∈ (plan R).working.domainUses,
      let region := match u.region with
        | .band => (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          u.sign u.owner).domain)
        | .collar => (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          u.sign u.owner).collar)
        | .fringe => (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          u.sign u.owner).fringe)
      match u.backgroundNode with
      | none => region ⊆ QD u.sign u.label
      | some l => region ⊆ (narrowedQEval plan D compat seeds Qeval inputs narrow i).backgroundRawDomain
          l u.sign u.label)
    (hLQ : ∀ sign j, L = (Qeval i).lift sign j)
    (hLQt : ∀ sign, L = (Qeval i).terminalLift sign)
    (c : (polyPacketCore A p).Cutoff) (word : List (ComplexDerivativeSlot (n + k)))
    (z : ℂ) :
    (((hybridQEval plan D compat seeds Qeval inputs narrow i E_domain E L hL QD
      hQDopen hQDsub hQDband hQDuses hLQ hLQt).cutoff c).jet word z
      = ((Qeval i).cutoff c).jet word z) := rfl

/-- Entering collars of a band lie below its side. -/
theorem entering_belowSide {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {j : Fin m} (h : 0 < j.val) {z : ℂ}
    (hzc : z ∈ (G.room sign ⟨j.val - 1, by omega⟩).collar) (hzd : z ∈ (G.room sign j).domain) :
    z ∈ (G.room sign j).belowSide := by
  have hj : (j.val - 1) + 1 < m := by omega
  have hside := (Hilbert16.Separation.collar_inward_next G (j := ⟨j.val - 1, by omega⟩) hj hzc).2.2
  have he : (⟨(j.val - 1) + 1, hj⟩ : Fin m) = j := Fin.ext (by simp only; omega)
  rw [he] at hside
  exact ⟨hzd, hside.le⟩

/-- Input jet bounds at band labels on narrowed tests: response `raw_growth`
through derivative scope (`derivatives_sub_input`) and room coverage
(`cover_in`). Input-label membership and bounds-threshold readiness remain
as hypotheses (discharged by v4 co-hyps and threshold alignment). -/
theorem narrowedInputBound (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (e : Fin s) (i : ι)
    (sign' : Bool) (j : Fin m) (α : Space j.val)
    (w : List (ComplexDerivativeSlot (n + k)))
    (u : List (ComplexDerivativeSlot (n + k))) (hsub : u.Sublist w)
    (hw : w ∈ (plan R).working.derivatives)
    (hlab : (sign', ⟨j.castSucc, α⟩) ∈ (((A.data e).plan R).working.labels))
    (z : ℂ)
    (hzNarr : z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
      sign' j).belowSide)
    (start : ((inputs.respIn e).family.test i).workingAnchor -
      ((A.data e).plan R).working.backstep ≤ z.re)
    (hreadB : ((inputs.respIn e).bounds.threshold).Ready
      ((((inputs.respIn e).family.test i).path)) z.re) :
    logPlusNorm ((narrowedInputRawIn plan D compat seeds Qeval inputs narrow e i sign'
      ⟨j.castSucc, α⟩).jet u z)
      ≤ ((inputs.respIn e).bounds.constant *
          (((((inputs.respIn e).family.test i).geometry.determination
            sign' j).scale j z).re)
        + (inputs.respIn e).bounds.constant *
          ((((inputs.respIn e).family.test i).path.enteringExceptional j))) := by
  have hmemSeed : z ∈ ((seeds.test i).geometry.room sign' j).domain :=
    raiseStart_domain_sub _ _ (narrow.start_seed i sign' j) hzNarr.1
  have hre : narrow.start i < z.re := hzNarr.1.1
  have hmemResp : z ∈
      ((((inputs.respIn e).family.test i).geometry.room sign' j).belowSide) :=
    narrow.cover_Below_in e i sign' j z hre ⟨hmemSeed, hzNarr.2⟩
  have hword : u ∈ (((A.data e).plan R).working.derivatives) :=
    compat.derivatives_sub_input R e w hw u hsub
  have hB := (inputs.respIn e).bounds.raw_growth i sign' j α u hword z
    ⟨⟨hmemResp, start, hreadB⟩, Or.inl ⟨j, α, rfl, hlab, hmemResp⟩⟩
  exact hB

/-- Band-label input bounds from common readiness (bounds-Ready via shape
subsumption through the extended margin). -/
theorem narrowedInputBound_ready (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (e : Fin s) (i : ι)
    (sign' : Bool) (j : Fin m) (α : Space j.val)
    (w : List (ComplexDerivativeSlot (n + k)))
    (u : List (ComplexDerivativeSlot (n + k))) (hsub : u.Sublist w)
    (hw : w ∈ (plan R).working.derivatives)
    (hlab : (sign', ⟨j.castSucc, α⟩) ∈ (((A.data e).plan R).working.labels))
    (z : ℂ)
    (hzNarr : z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
      sign' j).belowSide)
    (start : ((inputs.respIn e).family.test i).workingAnchor -
      ((A.data e).plan R).working.backstep ≤ z.re)
    (hread : (commonThreshold plan D compat seeds Qeval inputs).Ready
      (seeds.test i).path z.re) :
    logPlusNorm ((narrowedInputRawIn plan D compat seeds Qeval inputs narrow e i sign'
      ⟨j.castSucc, α⟩).jet u z)
      ≤ (inputs.respIn e).bounds.constant *
          (((((inputs.respIn e).family.test i).geometry.determination
            sign' j).scale j z).re)
        + (inputs.respIn e).bounds.constant *
          ((((inputs.respIn e).family.test i).path.enteringExceptional j)) :=
  narrowedInputBound plan D compat seeds Qeval inputs narrow e i sign' j α w u hsub
    hw hlab z hzNarr start
    (commonThreshold_ready_BI plan D compat seeds Qeval inputs e i z.re hread)

/-- Band-label input bounds from output-label membership (via `labels_sub`). -/
theorem narrowedInputBound_ofOutput (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (e : Fin s) (i : ι)
    (sign' : Bool) (j : Fin m) (α : Space j.val)
    (w : List (ComplexDerivativeSlot (n + k)))
    (u : List (ComplexDerivativeSlot (n + k))) (hsub : u.Sublist w)
    (hw : w ∈ (plan R).working.derivatives)
    (hlabQ : (sign', ⟨j.castSucc, α⟩) ∈ (plan R).working.labels)
    (z : ℂ)
    (hzNarr : z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
      sign' j).belowSide)
    (start : ((inputs.respIn e).family.test i).workingAnchor -
      ((A.data e).plan R).working.backstep ≤ z.re)
    (hreadB : ((inputs.respIn e).bounds.threshold).Ready
      ((((inputs.respIn e).family.test i).path)) z.re) :
    logPlusNorm ((narrowedInputRawIn plan D compat seeds Qeval inputs narrow e i sign'
      ⟨j.castSucc, α⟩).jet u z)
      ≤ (inputs.respIn e).bounds.constant *
          (((((inputs.respIn e).family.test i).geometry.determination
            sign' j).scale j z).re)
        + (inputs.respIn e).bounds.constant *
          ((((inputs.respIn e).family.test i).path.enteringExceptional j)) :=
  narrowedInputBound plan D compat seeds Qeval inputs narrow e i sign' j α w u hsub
    hw (compat.labels_sub_input R e sign' ⟨j.castSucc, α⟩ hlabQ) z hzNarr start hreadB

/-- Fiber-sublabel input bounds from parent output membership (via
`labels_sub` into inputs, then input fiber closure). -/
theorem narrowedInputBound_fiber (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (e : Fin s) (i : ι)
    (sign' : Bool) (j : Fin m) (α : Space j.val)
    (w : List (ComplexDerivativeSlot (n + k)))
    (u : List (ComplexDerivativeSlot (n + k))) (hsub : u.Sublist w)
    (hw : w ∈ (plan R).working.derivatives)
    (hlabQ : (sign', ⟨j.castSucc, α⟩) ∈ (plan R).working.labels)
    (β : PacketLabel m) (hfib : polyFiberSublabel A sign' ⟨j.castSucc, α⟩ β)
    (z : ℂ)
    (hzNarr : z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
      sign' j).belowSide)
    (start : ((inputs.respIn e).family.test i).workingAnchor -
      ((A.data e).plan R).working.backstep ≤ z.re)
    (hread : (commonThreshold plan D compat seeds Qeval inputs).Ready
      (seeds.test i).path z.re) :
    logPlusNorm ((narrowedInputRawIn plan D compat seeds Qeval inputs narrow e i sign'
      β).jet u z)
      ≤ (inputs.respIn e).bounds.constant *
          (((((inputs.respIn e).family.test i).geometry.determination
            sign' j).scale j z).re)
        + (inputs.respIn e).bounds.constant *
          ((((inputs.respIn e).family.test i).path.enteringExceptional j)) := by
  have hIn : (sign', β) ∈ (((A.data e).plan R).working.labels) :=
    compat.fiber_closed_input R e sign' ⟨j.castSucc, α⟩ β
      (compat.labels_sub_input R e sign' ⟨j.castSucc, α⟩ hlabQ) hfib
  obtain ⟨f, g, fib, rfl | rfl⟩ := hfib
  · exact narrowedInputBound_ready plan D compat seeds Qeval inputs narrow e i sign'
      j fib.val.1 w u hsub hw hIn z hzNarr start hread
  · exact narrowedInputBound_ready plan D compat seeds Qeval inputs narrow e i sign'
      j fib.val.2 w u hsub hw hIn z hzNarr start hread

/-- Full Q raw-growth bound on narrowed tests: the band-scoped induction
instantiated with input-label membership (tops by `labels_sub`, steps by
fiber closure), input bounds by `narrowedInputBound_ready`, combined and
affine-closed with determination comparison. -/
theorem narrowedQRawGrowth (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (w : List (ComplexDerivativeSlot (n + k)))
    (hlabQ : (sign, ⟨j.castSucc, α⟩) ∈ (plan R).working.labels)
    (hwQ : w ∈ (plan R).working.derivatives)
    (L : Tag)
    (hL : ∀ (jj : Fin s) (sign' : Bool) (α' : PacketLabel m),
      ((narrowedInputRawIn plan D compat seeds Qeval inputs narrow jj i sign'
        α').lift) = L)
    (K : ℕ) (hw : w.length ≤ K)
    (Nf : ℝ) (hNf0 : 0 ≤ Nf)
    (hFiber : ∀ (A' B' : RawCoefficientFamily Tag m n k b) (sign : Bool)
      (d : Fin (m + 1)) (μ : Space d.val),
      ((rawProductFiberFinset A' B' sign d μ).card : ℝ) ≤ Nf)
    (z : ℂ)
    (hz : z ∈ qEvalDomain
      (fun e sign' α' => (((inputs.respIn e).evaluation i).domain sign' α')))
    (hzNarr : z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
      sign j).belowSide)
    (S : ℝ)
    (hSdef : S = ((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination
        sign j).scale j z).re))
    (starts : ∀ e, ((inputs.respIn e).family.test i).workingAnchor -
      ((A.data e).plan R).working.backstep ≤ z.re)
    (hread : (commonThreshold plan D compat seeds Qeval inputs).Ready
      (seeds.test i).path z.re)
    (p : PacketPolynomial s) :
    logPlusNorm ((polyRawFamily_evalAux p
      (fun e sign' α' => (((inputs.respIn e).evaluation i).domain sign' α'))
      (fun jj sign' α' => narrowedInputRawIn plan D compat seeds Qeval inputs narrow
        jj i sign' α') L hL sign ⟨j.castSucc, α⟩).1.jet w z)
      ≤ polyRawLogCoeff₁
          (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|)
          Nf ((2 ^ K : ℕ) : ℝ) p * S
        + polyRawLogCoeff₀
            (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|)
            (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂
              + (inputs.respIn kk).bounds.constant *
                (((inputs.respIn kk).family.test i).path.enteringExceptional j)|)
            Nf ((2 ^ K : ℕ) : ℝ) p := by
  have hSmem : z ∈ ((seeds.test i).geometry.room sign j).domain :=
    raiseStart_domain_sub _ _ (narrow.start_seed i sign j) (BandRoom.belowSide_subset_domain _ hzNarr)
  have hS1 : 1 ≤ S := by
    rw [hSdef]
    exact narrow.scale_ge i sign j z hSmem
  have hS : 0 ≤ S := by linarith
  have hre : narrow.start i < z.re := hzNarr.1.1
  -- Determination comparison at z, for every tuple entry.
  have hdet : ∀ jj, ((((inputs.respIn jj).family.test i).geometry.determination
      sign j).scale j z).re
      ≤ (inputs.detIn jj).K₁ * S + (inputs.detIn jj).K₂ := by
    intro jj
    have hmemResp : z ∈
        ((((inputs.respIn jj).family.test i).geometry.room sign j).domain) :=
      narrow.cover_in jj i sign j z hre hSmem
    have h := (inputs.detIn jj).compare i sign j z hSmem hmemResp
    rw [hSdef]
    exact h
  -- Per-entry input bounds at closure members.
  have hBinEntry : ∀ (e : Fin s) (sign' : Bool) (j' : Fin m) (π : Space j'.val)
      (u : List (ComplexDerivativeSlot (n + k))),
      ((sign', ⟨j'.castSucc, π⟩) ∈ (((A.data e).plan R).working.labels)
        ∧ sign' = sign ∧ (⟨j'.castSucc, π⟩ : PacketLabel m).1 = j.castSucc) →
      u.Sublist w →
        logPlusNorm ((narrowedInputRawIn plan D compat seeds Qeval inputs narrow
          e i sign' ⟨j'.castSucc, π⟩).jet u z)
          ≤ ((inputs.respIn e).bounds.constant *
              (((((inputs.respIn e).family.test i).geometry.determination
                sign j).scale j z).re)
            + (inputs.respIn e).bounds.constant *
              ((((inputs.respIn e).family.test i).path.enteringExceptional j))) := by
    intro e sign' j' π u hPmem hsub
    obtain ⟨hmem, hsign, hband⟩ := hPmem
    subst sign'
    have hfst : j'.castSucc = j.castSucc := hband
    have hval : (j'.castSucc).val = (j.castSucc).val := congrArg Fin.val hfst
    have hjj : j' = j := Fin.ext (show j'.val = j.val from hval)
    subst j'
    exact narrowedInputBound_ready plan D compat seeds Qeval inputs narrow e i sign
      j π w u hsub hwQ hmem z hzNarr (starts e) hread
  have hC : ∀ jj, 0 ≤ (inputs.respIn jj).bounds.constant :=
    fun jj => le_of_lt (inputs.respIn jj).bounds.constant_positive
  have hK₁ : ∀ jj, 0 ≤ (inputs.detIn jj).K₁ :=
    fun jj => (inputs.detIn jj).K₁_nonneg
  have hfold : ∀ jj,
      ((inputs.respIn jj).bounds.constant *
          (((((inputs.respIn jj).family.test i).geometry.determination
            sign j).scale j z).re)
        + (inputs.respIn jj).bounds.constant *
          ((((inputs.respIn jj).family.test i).path.enteringExceptional j)))
      ≤ ((inputs.respIn jj).bounds.constant * (inputs.detIn jj).K₁) * S
        + ((inputs.respIn jj).bounds.constant * (inputs.detIn jj).K₂
          + (inputs.respIn jj).bounds.constant *
            ((((inputs.respIn jj).family.test i).path.enteringExceptional j))) := by
    intro jj
    have hd := hdet jj
    have hmul := mul_le_mul_of_nonneg_left hd (hC jj)
    have heq : (inputs.respIn jj).bounds.constant *
          ((inputs.detIn jj).K₁ * S + (inputs.detIn jj).K₂)
        = ((inputs.respIn jj).bounds.constant * (inputs.detIn jj).K₁) * S
          + (inputs.respIn jj).bounds.constant * (inputs.detIn jj).K₂ := by ring
    rw [heq] at hmul
    linarith
  have hcomb := polyInputLogBound_combine
    (fun jj => (inputs.respIn jj).bounds.constant * (inputs.detIn jj).K₁)
    (fun jj => (inputs.respIn jj).bounds.constant * (inputs.detIn jj).K₂
      + (inputs.respIn jj).bounds.constant *
        ((((inputs.respIn jj).family.test i).path.enteringExceptional j)))
    S hS (fun jj => (inputs.respIn jj).bounds.constant *
      (((((inputs.respIn jj).family.test i).geometry.determination
        sign j).scale j z).re)
      + (inputs.respIn jj).bounds.constant *
        ((((inputs.respIn jj).family.test i).path.enteringExceptional j)))
    (fun jj => hfold jj)
  have hBinU : ∀ (e : Fin s) (sign' : Bool) (j' : Fin m) (π : Space j'.val)
      (u : List (ComplexDerivativeSlot (n + k))),
      ((sign', ⟨j'.castSucc, π⟩) ∈ (((A.data e).plan R).working.labels)
        ∧ sign' = sign ∧ (⟨j'.castSucc, π⟩ : PacketLabel m).1 = j.castSucc) →
      u.Sublist w →
        logPlusNorm ((narrowedInputRawIn plan D compat seeds Qeval inputs narrow
          e i sign' ⟨j'.castSucc, π⟩).jet u z)
          ≤ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) * S
            + ∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂
              + (inputs.respIn kk).bounds.constant *
                (((inputs.respIn kk).family.test i).path.enteringExceptional j)| := by
    intro e sign' j' π u hPmem hsub
    exact (hBinEntry e sign' j' π u hPmem hsub).trans (hcomb e)
  have hBin0 : 0 ≤ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) * S
      + ∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂
        + (inputs.respIn kk).bounds.constant *
          (((inputs.respIn kk).family.test i).path.enteringExceptional j)| :=
    add_nonneg (mul_nonneg (Finset.sum_nonneg (fun kk _ => abs_nonneg _)) hS)
      (Finset.sum_nonneg (fun kk _ => abs_nonneg _))
  have hNs0 : (0 : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPtop : ∀ e, ((sign, ⟨j.castSucc, α⟩) ∈ (((A.data e).plan R).working.labels)
      ∧ sign = sign ∧ ((⟨j.castSucc, α⟩ : PacketLabel m).1 = j.castSucc)) :=
    fun e => ⟨compat.labels_sub_input R e sign ⟨j.castSucc, α⟩ hlabQ, rfl, rfl⟩
  have hPclosed : ∀ (e : Fin s) (sign' : Bool) (j' : Fin m)
      (π sub : Space j'.val),
      ((sign', ⟨j'.castSucc, π⟩) ∈ (((A.data e).plan R).working.labels)
        ∧ sign' = sign ∧ (⟨j'.castSucc, π⟩ : PacketLabel m).1 = j.castSucc) →
      polyFiberStep A sign' j' π sub →
      ((sign', ⟨j'.castSucc, sub⟩) ∈ (((A.data e).plan R).working.labels)
        ∧ sign' = sign ∧ ((⟨j'.castSucc, sub⟩ : PacketLabel m).1 = j.castSucc)) := by
    intro e sign' j' π sub hPmem hstep
    obtain ⟨hmem, hsign, hband⟩ := hPmem
    refine ⟨compat.fiber_closed_input R e sign' _ _
      hmem (polyFiberStep_sublabel A sign' j' hstep), hsign, ?_⟩
    exact hband
  have hQ := polyRawFamily_jet_logLe_bandScoped
    (fun e sign' α' => (((inputs.respIn e).evaluation i).domain sign' α'))
    (fun jj sign' α' => narrowedInputRawIn plan D compat seeds Qeval inputs narrow
      jj i sign' α') L hL
    ((∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) * S
      + ∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂
        + (inputs.respIn kk).bounds.constant *
          (((inputs.respIn kk).family.test i).path.enteringExceptional j)|)
    Nf K hBin0 hNf0 hFiber z hz w
    (fun e sign' α' => (sign', α') ∈ (((A.data e).plan R).working.labels)
      ∧ sign' = sign ∧ α'.1 = j.castSucc)
    hPclosed hBinU p sign j α hPtop w (List.Sublist.refl w) hw
  have haff := polyRawLogBound_affine
    ((∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) * S
      + ∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂
        + (inputs.respIn kk).bounds.constant *
          (((inputs.respIn kk).family.test i).path.enteringExceptional j)|)
    (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|)
    (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂
      + (inputs.respIn kk).bounds.constant *
        (((inputs.respIn kk).family.test i).path.enteringExceptional j)|)
    Nf ((2 ^ K : ℕ) : ℝ) S hNf0 hNs0 le_rfl p
  exact hQ.trans haff

/-- Uniform Q raw constant: band-summed affine coefficients from input
response constants, determination comparison and response exceptional
scales (all fixed data, so one constant serves every band/label/word). -/
def hybridQRawConst (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (i : ι) (Nf : ℝ) : ℝ :=
  ∑ jj : Fin m, (polyRawLogCoeff₁
    (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|)
    Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p
  + polyRawLogCoeff₀
    (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|)
    (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂ + (inputs.respIn kk).bounds.constant * ((((inputs.respIn kk).family.test i).path.enteringExceptional jj))|)
    Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p)

/-- Uniform `raw_growth` for hybrid Q evaluations: the pointwise affine
bound with per-band constants majorized by a band sum, absorbing the
additive part through `1 ≤ scale`. -/
theorem hybridUniformRawGrowth (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι)
    (L : Tag)
    (hL : ∀ (jj : Fin s) (sign' : Bool) (α' : PacketLabel m),
      ((narrowedInputRawIn plan D compat seeds Qeval inputs narrow jj i sign'
        α').lift) = L)
    (Nf : ℝ) (hNf0 : 0 ≤ Nf)
    (hFiber : ∀ (A' B' : RawCoefficientFamily Tag m n k b) (sign : Bool)
      (d : Fin (m + 1)) (μ : Space d.val),
      ((rawProductFiberFinset A' B' sign d μ).card : ℝ) ≤ Nf)
    (QD : Bool → PacketLabel m → Set ℂ)
    (hQDopen : ∀ sign α, IsOpen (QD sign α))
    (hQDsub : ∀ sign α, QD sign α ⊆ qEvalDomain
      (fun e sign' α' => (((inputs.respIn e).evaluation i).domain sign' α')))
    (hQDband : ∀ sign (j : Fin m) (α : Space j.val),
      (sign, ⟨j.castSucc, α⟩) ∈ (plan R).working.labels →
        (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          sign j).domain ⊆ QD sign ⟨j.castSucc, α⟩))
    (hQDuses : ∀ u ∈ (plan R).working.domainUses,
      let region := match u.region with
        | .band => (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          u.sign u.owner).domain)
        | .collar => (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          u.sign u.owner).collar)
        | .fringe => (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          u.sign u.owner).fringe)
      match u.backgroundNode with
      | none => region ⊆ QD u.sign u.label
      | some l => region ⊆ (narrowedQEval plan D compat seeds Qeval inputs narrow i).backgroundRawDomain
          l u.sign u.label)
    (hLQ : ∀ sign j, L = (Qeval i).lift sign j)
    (hLQt : ∀ sign, L = (Qeval i).terminalLift sign)
    (z : ℂ)
    (hz : z ∈ qEvalDomain
      (fun e sign' α' => (((inputs.respIn e).evaluation i).domain sign' α')))
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (w : List (ComplexDerivativeSlot (n + k)))
    (hlabQ : (sign, ⟨j.castSucc, α⟩) ∈ (plan R).working.labels)
    (hwQ : w ∈ (plan R).working.derivatives)
    (hzRoom : z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
      sign j).belowSide)
    (S : ℝ)
    (hSdef : S = ((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination
      sign j).scale j z).re))
    (starts : ∀ e, ((inputs.respIn e).family.test i).workingAnchor -
      ((A.data e).plan R).working.backstep ≤ z.re)
    (hread : (commonThreshold plan D compat seeds Qeval inputs).Ready
      (seeds.test i).path z.re) :
    logPlusNorm (((hybridQEval plan D compat seeds Qeval inputs narrow i
      (fun e sign' α' => (((inputs.respIn e).evaluation i).domain sign' α'))
      (fun jj sign' α' => narrowedInputRawIn plan D compat seeds Qeval inputs narrow
        jj i sign' α') L hL QD hQDopen hQDsub hQDband hQDuses hLQ hLQt).raw
      sign ⟨j.castSucc, α⟩).jet w z)
      ≤ (hybridQRawConst plan D compat seeds Qeval inputs i Nf)
        * (((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination
          sign j).scale j z).re))
        + (hybridQRawConst plan D compat seeds Qeval inputs i Nf)
        * ((narrowedTest plan D compat seeds Qeval inputs narrow i).path.enteringExceptional
          j) := by
  have hSmem : z ∈ ((seeds.test i).geometry.room sign j).domain :=
    raiseStart_domain_sub _ _ (narrow.start_seed i sign j) (BandRoom.belowSide_subset_domain _ hzRoom)
  have hS1 : 1 ≤ S := by
    rw [hSdef]
    exact narrow.scale_ge i sign j z hSmem
  have hS : 0 ≤ S := by linarith
  have hK : w.length ≤ ∑ w' ∈ (plan R).working.derivatives, w'.length :=
    Finset.single_le_sum (fun x _ => Nat.zero_le _) hwQ
  have hA1nn : 0 ≤ ∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁| :=
    Finset.sum_nonneg (fun kk _ => abs_nonneg _)
  have hA0nn : ∀ jj : Fin m, 0 ≤ ∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂ + (inputs.respIn kk).bounds.constant * ((((inputs.respIn kk).family.test i).path.enteringExceptional jj))| :=
    fun jj => Finset.sum_nonneg (fun kk _ => abs_nonneg _)
  have hNsnn : (0 : ℝ) ≤ ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hco1 : 0 ≤ polyRawLogCoeff₁ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p :=
    polyRawLogCoeff₁_nonneg _ _ _ hA1nn hNf0 hNsnn p
  have hco0 : ∀ jj : Fin m, 0 ≤ polyRawLogCoeff₀ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂ + (inputs.respIn kk).bounds.constant * ((((inputs.respIn kk).family.test i).path.enteringExceptional jj))|) Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p :=
    fun jj => polyRawLogCoeff₀_nonneg _ _ _ _ (hA0nn jj) hNf0 hNsnn p
  have hB := narrowedQRawGrowth plan D compat seeds Qeval inputs narrow i sign j α w
    hlabQ hwQ L hL (∑ w' ∈ (plan R).working.derivatives, w'.length) hK Nf hNf0 hFiber
    z hz hzRoom S hSdef starts hread p
  have hQnn : 0 ≤ hybridQRawConst plan D compat seeds Qeval inputs i Nf := by
    simp only [hybridQRawConst]
    exact Finset.sum_nonneg (fun jj _ => add_nonneg hco1 (hco0 jj))
  have hmem : polyRawLogCoeff₁ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p + polyRawLogCoeff₀ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂ + (inputs.respIn kk).bounds.constant * ((inputs.respIn kk).family.test i).path.enteringExceptional j|) Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p ≤ hybridQRawConst plan D compat seeds Qeval inputs i Nf := by
    simp only [hybridQRawConst]
    exact Finset.single_le_sum (fun jj _ => add_nonneg hco1 (hco0 jj)) (Finset.mem_univ j)
  have hexcQ : 0 ≤ ((narrowedTest plan D compat seeds Qeval inputs narrow i).path.enteringExceptional j) :=
    path_enteringExceptional_nonneg _ j
  have hCS : (polyRawLogCoeff₁ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p + polyRawLogCoeff₀ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂ + (inputs.respIn kk).bounds.constant * ((inputs.respIn kk).family.test i).path.enteringExceptional j|) Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p) * S ≤ (hybridQRawConst plan D compat seeds Qeval inputs i Nf) * S :=
    mul_le_mul_of_nonneg_right hmem hS
  have hC0 : polyRawLogCoeff₀ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂ + (inputs.respIn kk).bounds.constant * ((inputs.respIn kk).family.test i).path.enteringExceptional j|) Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p ≤ polyRawLogCoeff₀ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂ + (inputs.respIn kk).bounds.constant * ((inputs.respIn kk).family.test i).path.enteringExceptional j|) Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p * S :=
    le_mul_of_one_le_right (hco0 j) hS1
  have hexc : 0 ≤ (hybridQRawConst plan D compat seeds Qeval inputs i Nf) * ((narrowedTest plan D compat seeds Qeval inputs narrow i).path.enteringExceptional j) :=
    mul_nonneg hQnn hexcQ
  have hfin : logPlusNorm (((hybridQEval plan D compat seeds Qeval inputs narrow i (fun e sign' α' => (((inputs.respIn e).evaluation i).domain sign' α')) (fun jj sign' α' => narrowedInputRawIn plan D compat seeds Qeval inputs narrow jj i sign' α') L hL QD hQDopen hQDsub hQDband hQDuses hLQ hLQt).raw sign ⟨j.castSucc, α⟩).jet w z) ≤ polyRawLogCoeff₁ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p * S + polyRawLogCoeff₀ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂ + (inputs.respIn kk).bounds.constant * ((inputs.respIn kk).family.test i).path.enteringExceptional j|) Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p := hB
  rw [hSdef] at hfin hCS hC0
  rw [add_mul] at hCS
  exact (hfin.trans (add_le_add le_rfl hC0)).trans
    (hCS.trans (le_add_of_nonneg_right hexc))

/-- Common-threshold comparisons diverge on narrowed tests (same shapes
and paths as seeds). -/
theorem narrowedComparisonsDiverge (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) (e : RateExpression m × ℝ)
    (he : e ∈ (commonThreshold plan D compat seeds Qeval inputs).comparisons) :
    Filter.Tendsto (e.1.eval ((narrowedTest plan D compat seeds Qeval inputs narrow i).path))
      Filter.atTop Filter.atTop := by
  have hmap : e ∈ seeds.threshold.comparisons.map
      (fun t => (t.1, t.2 + thresholdDomMargin plan D compat seeds Qeval inputs)) := he
  obtain ⟨s, hs, hfe⟩ := List.mem_map.mp hmap
  have heq : s.1 = e.1 := by rw [← hfe]
  have hT := seeds.comparisons_diverge i s hs
  rw [← heq]
  exact hT

/-- Uniform growth with a positive constant (band sum plus one). -/
theorem hybridUniformRawGrowthPlus1 (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι)
    (L : Tag)
    (hL : ∀ (jj : Fin s) (sign' : Bool) (α' : PacketLabel m),
      ((narrowedInputRawIn plan D compat seeds Qeval inputs narrow jj i sign'
        α').lift) = L)
    (Nf : ℝ) (hNf0 : 0 ≤ Nf)
    (hFiber : ∀ (A' B' : RawCoefficientFamily Tag m n k b) (sign : Bool)
      (d : Fin (m + 1)) (μ : Space d.val),
      ((rawProductFiberFinset A' B' sign d μ).card : ℝ) ≤ Nf)
    (QD : Bool → PacketLabel m → Set ℂ)
    (hQDopen : ∀ sign α, IsOpen (QD sign α))
    (hQDsub : ∀ sign α, QD sign α ⊆ qEvalDomain
      (fun e sign' α' => (((inputs.respIn e).evaluation i).domain sign' α')))
    (hQDband : ∀ sign (j : Fin m) (α : Space j.val),
      (sign, ⟨j.castSucc, α⟩) ∈ (plan R).working.labels →
        (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          sign j).domain ⊆ QD sign ⟨j.castSucc, α⟩))
    (hQDuses : ∀ u ∈ (plan R).working.domainUses,
      let region := match u.region with
        | .band => (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          u.sign u.owner).domain)
        | .collar => (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          u.sign u.owner).collar)
        | .fringe => (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          u.sign u.owner).fringe)
      match u.backgroundNode with
      | none => region ⊆ QD u.sign u.label
      | some l => region ⊆ (narrowedQEval plan D compat seeds Qeval inputs narrow i).backgroundRawDomain
          l u.sign u.label)
    (hLQ : ∀ sign j, L = (Qeval i).lift sign j)
    (hLQt : ∀ sign, L = (Qeval i).terminalLift sign)
    (z : ℂ)
    (hz : z ∈ qEvalDomain
      (fun e sign' α' => (((inputs.respIn e).evaluation i).domain sign' α')))
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (w : List (ComplexDerivativeSlot (n + k)))
    (hlabQ : (sign, ⟨j.castSucc, α⟩) ∈ (plan R).working.labels)
    (hwQ : w ∈ (plan R).working.derivatives)
    (hzRoom : z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
      sign j).belowSide)
    (S : ℝ)
    (hSdef : S = ((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination
      sign j).scale j z).re))
    (starts : ∀ e, ((inputs.respIn e).family.test i).workingAnchor -
      ((A.data e).plan R).working.backstep ≤ z.re)
    (hread : (commonThreshold plan D compat seeds Qeval inputs).Ready
      (seeds.test i).path z.re) :
    logPlusNorm (((hybridQEval plan D compat seeds Qeval inputs narrow i
      (fun e sign' α' => (((inputs.respIn e).evaluation i).domain sign' α'))
      (fun jj sign' α' => narrowedInputRawIn plan D compat seeds Qeval inputs narrow
        jj i sign' α') L hL QD hQDopen hQDsub hQDband hQDuses hLQ hLQt).raw
      sign ⟨j.castSucc, α⟩).jet w z)
      ≤ ((hybridQRawConst plan D compat seeds Qeval inputs i Nf) + 1)
        * (((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination
          sign j).scale j z).re))
        + ((hybridQRawConst plan D compat seeds Qeval inputs i Nf) + 1)
        * ((narrowedTest plan D compat seeds Qeval inputs narrow i).path.enteringExceptional
          j) := by
  have hB := hybridUniformRawGrowth plan D compat seeds Qeval inputs narrow i L hL Nf
    hNf0 hFiber QD hQDopen hQDsub hQDband hQDuses hLQ hLQt z hz sign j α w hlabQ hwQ
    hzRoom S hSdef starts hread
  have hSmem : z ∈ ((seeds.test i).geometry.room sign j).domain :=
    raiseStart_domain_sub _ _ (narrow.start_seed i sign j) (BandRoom.belowSide_subset_domain _ hzRoom)
  have hS : 0 ≤ S := by
    have hS1 : 1 ≤ S := by
      rw [hSdef]
      exact narrow.scale_ge i sign j z hSmem
    linarith
  have hexcQ : 0 ≤ ((narrowedTest plan D compat seeds Qeval inputs narrow i).path.enteringExceptional
      j) :=
    path_enteringExceptional_nonneg _ j
  have hQnn : 0 ≤ hybridQRawConst plan D compat seeds Qeval inputs i Nf := by
    simp only [hybridQRawConst]
    exact Finset.sum_nonneg (fun jj _ => add_nonneg
      (polyRawLogCoeff₁_nonneg _ _ _
        (Finset.sum_nonneg (fun kk _ => abs_nonneg _)) hNf0
        (Nat.cast_nonneg _) p)
      (polyRawLogCoeff₀_nonneg _ _ _ _
        (Finset.sum_nonneg (fun kk _ => abs_nonneg _)) hNf0
        (Nat.cast_nonneg _) p))
  linarith [hB, hS, hexcQ, hQnn]


theorem hybridUniformSideGrowth (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι)
    (L : Tag)
    (hL : ∀ (jj : Fin s) (sign' : Bool) (α' : PacketLabel m),
      ((narrowedInputRawIn plan D compat seeds Qeval inputs narrow jj i sign'
        α').lift) = L)
    (Nf : ℝ) (hNf0 : 0 ≤ Nf)
    (hFiber : ∀ (A' B' : RawCoefficientFamily Tag m n k b) (sign : Bool)
      (d : Fin (m + 1)) (μ : Space d.val),
      ((rawProductFiberFinset A' B' sign d μ).card : ℝ) ≤ Nf)
    (QD : Bool → PacketLabel m → Set ℂ)
    (hQDopen : ∀ sign α, IsOpen (QD sign α))
    (hQDsub : ∀ sign α, QD sign α ⊆ qEvalDomain
      (fun e sign' α' => (((inputs.respIn e).evaluation i).domain sign' α')))
    (hQDband : ∀ sign (j : Fin m) (α : Space j.val),
      (sign, ⟨j.castSucc, α⟩) ∈ (plan R).working.labels →
        (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          sign j).domain ⊆ QD sign ⟨j.castSucc, α⟩))
    (hQDuses : ∀ u ∈ (plan R).working.domainUses,
      let region := match u.region with
        | .band => (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          u.sign u.owner).domain)
        | .collar => (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          u.sign u.owner).collar)
        | .fringe => (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          u.sign u.owner).fringe)
      match u.backgroundNode with
      | none => region ⊆ QD u.sign u.label
      | some l => region ⊆ (narrowedQEval plan D compat seeds Qeval inputs narrow i).backgroundRawDomain
          l u.sign u.label)
    (hLQ : ∀ sign j, L = (Qeval i).lift sign j)
    (hLQt : ∀ sign, L = (Qeval i).terminalLift sign)
    (z : ℂ)
    (hz : z ∈ qEvalDomain
      (fun e sign' α' => (((inputs.respIn e).evaluation i).domain sign' α')))
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (w : List (ComplexDerivativeSlot (n + k)))
    (hlabQ : (sign, ⟨j.castSucc, α⟩) ∈ (plan R).working.labels)
    (hwQ : w ∈ (plan R).working.derivatives)
    (hzDom : z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
      sign j).belowSide)
    (S : ℝ)
    (hSdef : S = ((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination
      sign j).scale j z).re))
    (starts : ∀ e, ((inputs.respIn e).family.test i).workingAnchor -
      ((A.data e).plan R).working.backstep ≤ z.re)
    (hread : (commonThreshold plan D compat seeds Qeval inputs).Ready
      (seeds.test i).path z.re) :
    logPlusNorm (((hybridQEval plan D compat seeds Qeval inputs narrow i
      (fun e sign' α' => (((inputs.respIn e).evaluation i).domain sign' α'))
      (fun jj sign' α' => narrowedInputRawIn plan D compat seeds Qeval inputs narrow
        jj i sign' α') L hL QD hQDopen hQDsub hQDband hQDuses hLQ hLQt).raw
      sign ⟨j.castSucc, α⟩).jet w z)
      ≤ ((hybridQRawConst plan D compat seeds Qeval inputs i Nf) + 1)
        * (((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination
          sign j).scale j z).re)) := by
  have hSmem : z ∈ ((seeds.test i).geometry.room sign j).domain :=
    raiseStart_domain_sub _ _ (narrow.start_seed i sign j) (BandRoom.belowSide_subset_domain _ hzDom)
  have hS1 : 1 ≤ S := by
    rw [hSdef]
    exact narrow.scale_ge i sign j z hSmem
  have hS : 0 ≤ S := by linarith
  have hK : w.length ≤ ∑ w' ∈ (plan R).working.derivatives, w'.length :=
    Finset.single_le_sum (fun x _ => Nat.zero_le _) hwQ
  have hA1nn : 0 ≤ ∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁| :=
    Finset.sum_nonneg (fun kk _ => abs_nonneg _)
  have hA0nn : ∀ jj : Fin m, 0 ≤ ∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂ + (inputs.respIn kk).bounds.constant * ((((inputs.respIn kk).family.test i).path.enteringExceptional jj))| :=
    fun jj => Finset.sum_nonneg (fun kk _ => abs_nonneg _)
  have hNsnn : (0 : ℝ) ≤ ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hco1 : 0 ≤ polyRawLogCoeff₁ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p :=
    polyRawLogCoeff₁_nonneg _ _ _ hA1nn hNf0 hNsnn p
  have hco0 : ∀ jj : Fin m, 0 ≤ polyRawLogCoeff₀ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂ + (inputs.respIn kk).bounds.constant * ((((inputs.respIn kk).family.test i).path.enteringExceptional jj))|) Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p :=
    fun jj => polyRawLogCoeff₀_nonneg _ _ _ _ (hA0nn jj) hNf0 hNsnn p
  have hB := narrowedQRawGrowth plan D compat seeds Qeval inputs narrow i sign j α w
    hlabQ hwQ L hL (∑ w' ∈ (plan R).working.derivatives, w'.length) hK Nf hNf0 hFiber
    z hz hzDom S hSdef starts hread p
  have hmem : polyRawLogCoeff₁ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p + polyRawLogCoeff₀ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂ + (inputs.respIn kk).bounds.constant * ((inputs.respIn kk).family.test i).path.enteringExceptional j|) Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p ≤ hybridQRawConst plan D compat seeds Qeval inputs i Nf := by
    simp only [hybridQRawConst]
    exact Finset.single_le_sum (fun jj _ => add_nonneg hco1 (hco0 jj)) (Finset.mem_univ j)
  have hC0 : polyRawLogCoeff₀ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂ + (inputs.respIn kk).bounds.constant * ((inputs.respIn kk).family.test i).path.enteringExceptional j|) Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p ≤ polyRawLogCoeff₀ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂ + (inputs.respIn kk).bounds.constant * ((inputs.respIn kk).family.test i).path.enteringExceptional j|) Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p * S :=
    le_mul_of_one_le_right (hco0 j) hS1
  have hle2 := mul_le_mul_of_nonneg_right (hmem.trans (le_add_of_nonneg_right zero_le_one)) hS
  have step := hB.trans (add_le_add le_rfl hC0)
  rw [hSdef] at step hle2
  rw [← add_mul] at step
  exact step.trans hle2

/-- Two evaluations of one lifted function agree on jets where their
lifts and inputs agree (both equal the representative jet). -/
theorem liftedEvaluation_jet_agree {Tag : Type} {d : ℕ}
    {g : LiftedFunction Tag d} {D₁ D₂ : Set ℂ} {I₁ I₂ : ℂ → ComplexSpace d}
    (E₁ : LiftedEvaluation g D₁ I₁) (E₂ : LiftedEvaluation g D₂ I₂)
    (hL : E₁.lift = E₂.lift) (hI : I₁ = I₂)
    (z : ℂ) (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂)
    (word : List (ComplexDerivativeSlot d)) :
    E₁.jet word z = E₂.jet word z := by
  subst hI
  obtain ⟨W, s, hWo, hzW, htag, hlocal⟩ := E₁.locally_represented z hz₁
  let hr : RepresentativeAt g E₁.lift (I₁ z) :=
    ⟨s, (hlocal z ⟨hzW, hz₁⟩).1, htag⟩
  let hr2 : RepresentativeAt g E₂.lift (I₁ z) :=
    ⟨s, (hlocal z ⟨hzW, hz₁⟩).1, htag.trans hL⟩
  let hr2' : RepresentativeAt g E₁.lift (I₁ z) :=
    ⟨s, (hlocal z ⟨hzW, hz₁⟩).1, htag⟩
  have e1 := evaluation_jet_at_representative E₁ hz₁ hr word
  have e2 := evaluation_jet_at_representative E₂ hz₂ hr2 word
  exact e1.trans ((representative_jet_eq g hr hr2' word).trans e2.symm)

/-- Jet agreement across propositionally equal lifted functions (e.g. tuple
logarithms vs ambient logarithms via `PacketTuple.logarithm`). -/
theorem liftedEvaluation_jet_agree_fun {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} {D₁ D₂ : Set ℂ} {I₁ I₂ : ℂ → ComplexSpace d}
    (hfun : g₁ = g₂) (E₁ : LiftedEvaluation g₁ D₁ I₁) (E₂ : LiftedEvaluation g₂ D₂ I₂)
    (hL : E₁.lift = E₂.lift) (hI : I₁ = I₂)
    (z : ℂ) (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂)
    (word : List (ComplexDerivativeSlot d)) :
    E₁.jet word z = E₂.jet word z := by
  subst hfun
  exact liftedEvaluation_jet_agree E₁ E₂ hL hI z hz₁ hz₂ word

/-- Ambient background-raw bounds on narrowed tests: seed jets agree with
response jets (shared atlas, matched lifts and inputs), so response
`background_raw_growth` transfers through determination comparison. -/
theorem narrowedBackgroundRawBound (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val) (l : Fin m)
    (hlab : RequestedBackgroundLabel ((D.plan R).working) sign j α l)
    (u : List (ComplexDerivativeSlot (n + k)))
    (hu : u ∈ (plan R).working.derivatives)
    (z : ℂ)
    (hzQ : z ∈ ((Qeval i).backgroundRawDomain l sign ⟨j.castSucc, α⟩))
    (hzR : z ∈ (((inputs.respC.evaluation i).backgroundRawDomain l sign ⟨j.castSucc, α⟩)))
    (hzNarr : z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
      sign j).belowSide)
    (S : ℝ)
    (hSdef : S = ((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination
      sign j).scale j z).re))
    (start : (inputs.respC.family.test i).workingAnchor - (D.plan R).working.backstep ≤ z.re)
    (demand : (inputs.respC.family.test i).BackgroundDemandAt (D.plan R).working l sign
      ⟨j.castSucc, α⟩ z)
    (hread : (commonThreshold plan D compat seeds Qeval inputs).Ready
      (seeds.test i).path z.re) :
    logPlusNorm (((Qeval i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet u z)
      ≤ (inputs.respC.bounds.constant * inputs.detC.K₁) * S
        + (inputs.respC.bounds.constant * inputs.detC.K₂
          + (inputs.respC.bounds.constant *
            (inputs.respC.family.test i).path.enteringExceptional j)) := by
  have hmemSeed : z ∈ ((seeds.test i).geometry.room sign j).domain :=
    raiseStart_domain_sub _ _ (narrow.start_seed i sign j) hzNarr.1
  have hre : narrow.start i < z.re := hzNarr.1.1
  have hmemResp : z ∈ (((inputs.respC.family.test i).geometry.room sign j).domain) :=
    narrow.cover_C i sign j z hre hmemSeed
  have hmemRespB : z ∈ (((inputs.respC.family.test i).geometry.room sign j).belowSide) :=
    narrow.cover_Below_C i sign j z hre ⟨hmemSeed, hzNarr.2⟩
  have hReady := commonThreshold_ready_BC plan D compat seeds Qeval inputs
    i z.re hread
  have hword : u ∈ ((D.plan R).working.derivatives) :=
    compat.derivatives_sub_C R u hu u (List.Sublist.refl u)
  -- Lift agreement across the shared atlas.
  have hLiftQ : ((Qeval i).backgroundRaw l sign ⟨j.castSucc, α⟩).lift = (Qeval i).lift sign j :=
    (Qeval i).backgroundRaw_lift l sign j α
  have hLiftR : ((inputs.respC.evaluation i).backgroundRaw l sign ⟨j.castSucc, α⟩).lift = ((inputs.respC.evaluation i).lift sign j) :=
    ((inputs.respC.evaluation i).backgroundRaw_lift l sign j α)
  have hL : ((Qeval i).backgroundRaw l sign ⟨j.castSucc, α⟩).lift = (((inputs.respC.evaluation i).backgroundRaw l sign ⟨j.castSucc, α⟩).lift) :=
    calc ((Qeval i).backgroundRaw l sign ⟨j.castSucc, α⟩).lift
        = ((Qeval i).lift sign j) := hLiftQ
      _ = ((inputs.evalC i).lift sign j) := (inputs.liftC i sign j).symm
      _ = (((inputs.respC.evaluation i).lift sign j)) :=
          (inputs.respC.lifts i sign j).symm
      _ = ((((inputs.respC.evaluation i).backgroundRaw l sign ⟨j.castSucc, α⟩).lift)) := hLiftR.symm
  have hI : ((seeds.test i).input) = (((inputs.respC.family.test i).input)) :=
    narrowedInput_eq_C plan D compat seeds Qeval inputs narrow i
  have hAgree : (((Qeval i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet u z)
      = ((((inputs.respC.evaluation i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet u z)) :=
    liftedEvaluation_jet_agree _ _ hL hI z hzQ hzR u
  have hRespBound := (inputs.respC.bounds).background_raw_growth
    i sign j α l hlab u hword z hmemRespB ⟨start, hReady⟩ demand
  have hdet : ((((inputs.respC.family.test i).geometry.determination sign j).scale j z).re) ≤ (inputs.detC.K₁) * S + (inputs.detC.K₂) := by
    have h := (inputs.detC).compare i sign j z hmemSeed hmemResp
    rw [hSdef]
    exact h
  have hC : 0 ≤ (inputs.respC.bounds.constant) :=
    le_of_lt (inputs.respC.bounds.constant_positive)
  have hfold : (inputs.respC.bounds.constant * (((inputs.respC.family.test i).geometry.determination sign j).scale j z).re) + (inputs.respC.bounds.constant * (inputs.respC.family.test i).path.enteringExceptional j) ≤ ((inputs.respC.bounds.constant * (inputs.detC.K₁))) * S + ((inputs.respC.bounds.constant * (inputs.detC.K₂)) + (inputs.respC.bounds.constant * (inputs.respC.family.test i).path.enteringExceptional j)) := by
    have hmul := mul_le_mul_of_nonneg_left hdet hC
    have heq : (inputs.respC.bounds.constant * ((inputs.detC.K₁) * S + (inputs.detC.K₂))) = ((inputs.respC.bounds.constant * (inputs.detC.K₁))) * S + (inputs.respC.bounds.constant * (inputs.detC.K₂)) := by ring
    rw [heq] at hmul
    linarith
  rw [hAgree]
  exact hRespBound.trans hfold

/-- Uniform ambient background constant: band-summed affine coefficients
from the ambient response constant, determination comparison and response
exceptional scales. -/
def hybridQBgConst (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (i : ι) : ℝ :=
  ∑ jj : Fin m, (|(inputs.respC.bounds.constant * inputs.detC.K₁)| + |(inputs.respC.bounds.constant * inputs.detC.K₂) + (inputs.respC.bounds.constant * ((inputs.respC.family.test i).path.enteringExceptional jj))|)

/-- Uniform `background_raw_growth` for hybrid Q evaluations. -/
theorem hybridUniformBackgroundRawGrowth (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val) (l : Fin m)
    (hlab : RequestedBackgroundLabel ((D.plan R).working) sign j α l)
    (u : List (ComplexDerivativeSlot (n + k)))
    (hu : u ∈ (plan R).working.derivatives)
    (z : ℂ)
    (hzQ : z ∈ ((Qeval i).backgroundRawDomain l sign ⟨j.castSucc, α⟩))
    (hzR : z ∈ (((inputs.respC.evaluation i).backgroundRawDomain l sign ⟨j.castSucc, α⟩)))
    (hzNarr : z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
      sign j).belowSide)
    (S : ℝ)
    (hSdef : S = ((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination
      sign j).scale j z).re))
    (start : (inputs.respC.family.test i).workingAnchor - (D.plan R).working.backstep ≤ z.re)
    (demand : (inputs.respC.family.test i).BackgroundDemandAt (D.plan R).working l sign
      ⟨j.castSucc, α⟩ z)
    (hread : (commonThreshold plan D compat seeds Qeval inputs).Ready
      (seeds.test i).path z.re) :
    logPlusNorm (((narrowedQEval plan D compat seeds Qeval inputs narrow i).backgroundRaw
      l sign ⟨j.castSucc, α⟩).jet u z)
      ≤ ((hybridQBgConst plan D compat seeds Qeval inputs i) + 1) * S
        + (((hybridQBgConst plan D compat seeds Qeval inputs i) + 1)
        * ((narrowedTest plan D compat seeds Qeval inputs narrow i).path.enteringExceptional j)) := by
  have hB := narrowedBackgroundRawBound plan D compat seeds Qeval inputs narrow i sign j α l hlab u hu z hzQ hzR hzNarr S hSdef start demand hread
  have hSmem : z ∈ ((seeds.test i).geometry.room sign j).domain :=
    raiseStart_domain_sub _ _ (narrow.start_seed i sign j) (BandRoom.belowSide_subset_domain _ hzNarr)
  have hS1 : 1 ≤ S := by
    rw [hSdef]
    exact narrow.scale_ge i sign j z hSmem
  have hS : 0 ≤ S := by linarith
  have hexcQ : 0 ≤ ((narrowedTest plan D compat seeds Qeval inputs narrow i).path.enteringExceptional j) :=
    path_enteringExceptional_nonneg _ j
  have hSnn1 : ∀ jj : Fin m, 0 ≤ |(inputs.respC.bounds.constant * inputs.detC.K₁)| :=
    fun _ => abs_nonneg _
  have hSnn2 : ∀ jj : Fin m, 0 ≤ |(inputs.respC.bounds.constant * inputs.detC.K₂) + (inputs.respC.bounds.constant * ((inputs.respC.family.test i).path.enteringExceptional jj))| :=
    fun _ => abs_nonneg _
  have hQnn : 0 ≤ hybridQBgConst plan D compat seeds Qeval inputs i := by
    simp only [hybridQBgConst]
    exact Finset.sum_nonneg (fun jj _ => add_nonneg (hSnn1 jj) (hSnn2 jj))
  have hMle : |(inputs.respC.bounds.constant * inputs.detC.K₁)| + |(inputs.respC.bounds.constant * inputs.detC.K₂ + (inputs.respC.bounds.constant * (inputs.respC.family.test i).path.enteringExceptional j))| ≤ hybridQBgConst plan D compat seeds Qeval inputs i := by
    simp only [hybridQBgConst]
    exact Finset.single_le_sum (fun jj _ => add_nonneg (hSnn1 jj) (hSnn2 jj)) (Finset.mem_univ j)
  have g1 : ((inputs.respC.bounds.constant * inputs.detC.K₁)) * S ≤ |(inputs.respC.bounds.constant * inputs.detC.K₁)| * S :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hS
  have g2 : ((inputs.respC.bounds.constant * inputs.detC.K₂ + (inputs.respC.bounds.constant * (inputs.respC.family.test i).path.enteringExceptional j))) ≤ |(inputs.respC.bounds.constant * inputs.detC.K₂ + (inputs.respC.bounds.constant * (inputs.respC.family.test i).path.enteringExceptional j))| * S :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hS1)
  have hMleS : (|(inputs.respC.bounds.constant * inputs.detC.K₁)| + |(inputs.respC.bounds.constant * inputs.detC.K₂ + (inputs.respC.bounds.constant * (inputs.respC.family.test i).path.enteringExceptional j))|) * S ≤ (hybridQBgConst plan D compat seeds Qeval inputs i) * S :=
    mul_le_mul_of_nonneg_right hMle hS
  have hQQ : (hybridQBgConst plan D compat seeds Qeval inputs i) ≤ (hybridQBgConst plan D compat seeds Qeval inputs i) + 1 := by linarith [hQnn]
  have hQS : (hybridQBgConst plan D compat seeds Qeval inputs i) * S ≤ (((hybridQBgConst plan D compat seeds Qeval inputs i) + 1)) * S :=
    mul_le_mul_of_nonneg_right hQQ hS
  have hexc : 0 ≤ (((hybridQBgConst plan D compat seeds Qeval inputs i) + 1)) * ((narrowedTest plan D compat seeds Qeval inputs narrow i).path.enteringExceptional j) :=
    mul_nonneg (by linarith [hQnn]) hexcQ
  have step := hB.trans (add_le_add g1 g2)
  rw [← add_mul] at step
  exact step.trans (hMleS.trans (hQS.trans (le_add_of_nonneg_right hexc)))


theorem hybridUniformBackgroundRawSide (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val) (l : Fin m)
    (hlab : RequestedBackgroundLabel ((D.plan R).working) sign j α l)
    (u : List (ComplexDerivativeSlot (n + k)))
    (hu : u ∈ (plan R).working.derivatives)
    (z : ℂ)
    (hzQ : z ∈ ((Qeval i).backgroundRawDomain l sign ⟨j.castSucc, α⟩))
    (hzR : z ∈ (((inputs.respC.evaluation i).backgroundRawDomain l sign ⟨j.castSucc, α⟩)))
    (hzDom : z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
      sign j).belowSide)
    (S : ℝ)
    (hSdef : S = ((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination
      sign j).scale j z).re))
    (start : (inputs.respC.family.test i).workingAnchor - (D.plan R).working.backstep ≤ z.re)
    (demand : (inputs.respC.family.test i).BackgroundDemandAt (D.plan R).working l sign
      ⟨j.castSucc, α⟩ z)
    (hread : (commonThreshold plan D compat seeds Qeval inputs).Ready
      (seeds.test i).path z.re) :
    logPlusNorm (((narrowedQEval plan D compat seeds Qeval inputs narrow i).backgroundRaw
      l sign ⟨j.castSucc, α⟩).jet u z)
      ≤ ((hybridQBgConst plan D compat seeds Qeval inputs i) + 1) * S := by
  have hB := narrowedBackgroundRawBound plan D compat seeds Qeval inputs narrow i sign j α l hlab u hu z hzQ hzR hzDom S hSdef start demand hread
  have hSmem : z ∈ ((seeds.test i).geometry.room sign j).domain :=
    raiseStart_domain_sub _ _ (narrow.start_seed i sign j) (BandRoom.belowSide_subset_domain _ hzDom)
  have hS1 : 1 ≤ S := by
    rw [hSdef]
    exact narrow.scale_ge i sign j z hSmem
  have hS : 0 ≤ S := by linarith
  have hSnn1 : ∀ jj : Fin m, 0 ≤ |(inputs.respC.bounds.constant * inputs.detC.K₁)| :=
    fun _ => abs_nonneg _
  have hSnn2 : ∀ jj : Fin m, 0 ≤ |(inputs.respC.bounds.constant * inputs.detC.K₂) + (inputs.respC.bounds.constant * ((inputs.respC.family.test i).path.enteringExceptional jj))| :=
    fun _ => abs_nonneg _
  have hQnn : 0 ≤ hybridQBgConst plan D compat seeds Qeval inputs i := by
    simp only [hybridQBgConst]
    exact Finset.sum_nonneg (fun jj _ => add_nonneg (hSnn1 jj) (hSnn2 jj))
  have hMle : |(inputs.respC.bounds.constant * inputs.detC.K₁)| + |(inputs.respC.bounds.constant * inputs.detC.K₂ + (inputs.respC.bounds.constant * (inputs.respC.family.test i).path.enteringExceptional j))| ≤ hybridQBgConst plan D compat seeds Qeval inputs i := by
    simp only [hybridQBgConst]
    exact Finset.single_le_sum (fun jj _ => add_nonneg (hSnn1 jj) (hSnn2 jj)) (Finset.mem_univ j)
  have g1 : ((inputs.respC.bounds.constant * inputs.detC.K₁)) * S ≤ |(inputs.respC.bounds.constant * inputs.detC.K₁)| * S :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hS
  have g2 : ((inputs.respC.bounds.constant * inputs.detC.K₂ + (inputs.respC.bounds.constant * (inputs.respC.family.test i).path.enteringExceptional j))) ≤ |(inputs.respC.bounds.constant * inputs.detC.K₂ + (inputs.respC.bounds.constant * (inputs.respC.family.test i).path.enteringExceptional j))| * S :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hS1)
  have hMleS : (|(inputs.respC.bounds.constant * inputs.detC.K₁)| + |(inputs.respC.bounds.constant * inputs.detC.K₂ + (inputs.respC.bounds.constant * (inputs.respC.family.test i).path.enteringExceptional j))|) * S ≤ (hybridQBgConst plan D compat seeds Qeval inputs i) * S :=
    mul_le_mul_of_nonneg_right hMle hS
  have hQQ : (hybridQBgConst plan D compat seeds Qeval inputs i) ≤ (hybridQBgConst plan D compat seeds Qeval inputs i) + 1 := by linarith [hQnn]
  have hQS : (hybridQBgConst plan D compat seeds Qeval inputs i) * S ≤ (((hybridQBgConst plan D compat seeds Qeval inputs i) + 1)) * S :=
    mul_le_mul_of_nonneg_right hQQ hS
  have step := hB.trans (add_le_add g1 g2)
  rw [← add_mul] at step
  exact step.trans (hMleS.trans hQS)


/-- Seed and input determination scales agree on narrowed domains: logarithm
`[]`-jets agree (shared logarithm functions, matched lifts and inputs), and
both satisfy `logarithm_identity` against their own determinations. -/
theorem narrowedDeterminationScale_agree (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hzNarr : z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
      sign j).domain) :
    ((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination
      sign j).scale j z).re) =
      ((((inputs.respC.family.test i).geometry.determination sign j).scale j z).re) := by
  have hre : narrow.start i < z.re := hzNarr.1
  have hseedDom : z ∈ ((seeds.test i).geometry.room sign j).domain :=
    raiseStart_domain_sub _ _ (narrow.start_seed i sign j) hzNarr
  have hrespDom : z ∈ (((inputs.respC.family.test i).geometry.room sign j).domain) :=
    narrow.cover_C i sign j z hre hseedDom
  have hLiftQ : ((Qeval i).logarithm sign j j).lift = (Qeval i).lift sign j :=
    (Qeval i).logarithm_lift sign j j
  have hLiftR : (((inputs.respC.evaluation i).logarithm sign j j).lift =
      ((inputs.respC.evaluation i).lift sign j)) :=
    ((inputs.respC.evaluation i).logarithm_lift sign j j)
  have hL : ((Qeval i).logarithm sign j j).lift =
      (((inputs.respC.evaluation i).logarithm sign j j).lift) :=
    (hLiftQ.trans (inputs.liftC i sign j).symm).trans
      ((inputs.respC.lifts i sign j).symm.trans hLiftR.symm)
  have hIseed : ((seeds.test i).input) = (((inputs.respC.family.test i).input)) := by
    have h1 : ((seeds.test i).input) =
        ((narrowedTest plan D compat seeds Qeval inputs narrow i).input) := rfl
    rw [h1]
    exact narrowedInput_eq_C plan D compat seeds Qeval inputs narrow i
  have hAg := liftedEvaluation_jet_agree
    ((Qeval i).logarithm sign j j)
    (((inputs.respC.evaluation i).logarithm sign j j)) hL hIseed z hseedDom hrespDom []
  have hidQ := (Qeval i).logarithm_identity sign j j z hseedDom
  have hidR := ((inputs.respC.evaluation i).logarithm_identity sign j j z hrespDom)
  show (Complex.exp ((((seeds.test i).geometry.determination sign j).logarithm j z))).re =
    (Complex.exp ((((inputs.respC.family.test i).geometry.determination sign j).logarithm j z))).re
  rw [← hidQ, ← hidR, hAg]

/-- Tuple-entry determination scales agree with seed scales on narrowed
domains: tuple cores share the ambient logarithm functions (`A.logarithm`),
so tuple log jets agree with seed log jets (matched lifts/inputs) and both
satisfy `logarithm_identity`. Needed for transition-remainder transfer
(weight scales coincide, so decay rates transport). -/
theorem narrowedTupleScale_agree (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (e : Fin s) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hzNarr : z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
      sign j).domain) :
    ((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination
      sign j).scale j z).re) =
      (((((inputs.respIn e).family.test i).geometry.determination sign j).scale j z).re) := by
  have hre : narrow.start i < z.re := hzNarr.1
  have hseedDom : z ∈ ((seeds.test i).geometry.room sign j).domain :=
    raiseStart_domain_sub _ _ (narrow.start_seed i sign j) hzNarr
  have hrespDom : z ∈ ((((inputs.respIn e).family.test i).geometry.room sign j).domain) :=
    narrow.cover_in e i sign j z hre hseedDom
  have hLiftQ : ((Qeval i).logarithm sign j j).lift = (Qeval i).lift sign j :=
    (Qeval i).logarithm_lift sign j j
  have hLiftR : ((((inputs.respIn e).evaluation i).logarithm sign j j).lift =
      (((inputs.respIn e).evaluation i).lift sign j)) :=
    (((inputs.respIn e).evaluation i).logarithm_lift sign j j)
  have hL : ((Qeval i).logarithm sign j j).lift =
      ((((inputs.respIn e).evaluation i).logarithm sign j j).lift) :=
    (hLiftQ.trans (inputs.liftIn e i sign j).symm).trans
      ((((inputs.respIn e).lifts i sign j).symm.trans hLiftR.symm))
  have hIseed : ((seeds.test i).input) = ((((inputs.respIn e).family.test i).input)) := by
    have h1 : ((seeds.test i).input) =
        ((narrowedTest plan D compat seeds Qeval inputs narrow i).input) := rfl
    rw [h1]
    exact narrowedInput_eq_in plan D compat seeds Qeval inputs narrow e i
  have hfun : (A.core e).logarithm sign j j = C.logarithm sign j j := by
    rw [A.logarithm e]
  have hchain : ((Qeval i).logarithm sign j j).jet [] z =
      ((((inputs.respIn e).evaluation i).logarithm sign j j).jet [] z) :=
    liftedEvaluation_jet_agree_fun hfun.symm
      ((Qeval i).logarithm sign j j)
      (((inputs.respIn e).evaluation i).logarithm sign j j) hL hIseed z hseedDom hrespDom []
  have hidQ := (Qeval i).logarithm_identity sign j j z hseedDom
  have hidR := (((inputs.respIn e).evaluation i).logarithm_identity sign j j z hrespDom)
  show (Complex.exp ((((seeds.test i).geometry.determination sign j).logarithm j z))).re =
    (Complex.exp ((((((inputs.respIn e).family.test i).geometry.determination sign j).logarithm j z)))).re
  rw [← hidQ, ← hidR, hchain]

/-- Request transitions lie in the output working transitions (plan refines
the request). Supplies truncation hypotheses for transition fields. -/
theorem transitionWorking_mem (R : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) :
    t ∈ (plan R).working.transitions := by
  obtain ⟨_, _, _, _, _, _, htrans, _, _, _, _, _, _⟩ := (plan R).refines
  exact htrans t ht

/-- The transition remainder function (ambient values): parent raw minus
truncated children, with exponential weights from the current band
logarithm. The polynomial index enters through the supplied value
functions and terms. -/
def transferRemainderFun (j : Fin m) (α : Space j.val)
    (terms : Finset ℝ) (Jr : PacketLabel m → ComplexSpace (n + k) → ℂ)
    (Jl : ComplexSpace (n + k) → ℂ) : ComplexSpace (n + k) → ℂ :=
  fun x => Jr ⟨j.castSucc, α⟩ x - ∑ a ∈ terms,
    Complex.exp (-(a : ℂ) * Complex.exp (Jl x)) * Jr (PacketLabel.child j α a) x

/-- Constant transition remainders vanish: with singleton `{0}` terms the
single weight is `exp 0 = 1` regardless of logarithms, and parent/child
const values agree by prefix alignment. Needs no log agreement. -/
theorem constTransferRemainder_eq_zero {z0 : ℂ} {terms : Finset ℝ} (hterms : terms = {0})
    {Jr : PacketLabel m → ComplexSpace (n + k) → ℂ} {Jl : ComplexSpace (n + k) → ℂ}
    (hJr : ∀ α : PacketLabel m, Jr α = fun _ => if α.2 = 0 then z0 else 0)
    (j : Fin m) (α : Space j.val) :
    transferRemainderFun j α terms Jr Jl = 0 := by
  funext x
  have e2 : (PacketLabel.child j α (0 : ℝ)).2 = Fin.snoc (α := fun _ => ℝ) α (0 : ℝ) := rfl
  have hsnoc : (Fin.snoc (α := fun _ => ℝ) α (0 : ℝ)) = 0 ↔ α = 0 := by
    constructor
    · intro h
      funext i
      have hi := congrFun h i.castSucc
      simpa using hi
    · intro h
      subst h
      funext i
      refine Fin.lastCases ?_ ?_ i <;> simp
  have hc : (if (⟨j.castSucc, α⟩ : PacketLabel m).2 = 0 then z0 else 0) =
      (if (PacketLabel.child j α 0).2 = 0 then z0 else 0) := by
    have e1 : (⟨j.castSucc, α⟩ : PacketLabel m).2 = α := rfl
    have hcond : ((⟨j.castSucc, α⟩ : PacketLabel m).2 = 0) ↔
        ((PacketLabel.child j α 0).2 = 0) := by
      rw [e1, e2]
      exact hsnoc.symm
    simp only [hcond]
  have hJrP : Jr ⟨j.castSucc, α⟩ x = (if (⟨j.castSucc, α⟩ : PacketLabel m).2 = 0 then z0 else 0) := by
    rw [hJr]
  have hJrC : Jr (PacketLabel.child j α 0) x = (if (PacketLabel.child j α 0).2 = 0 then z0 else 0) := by
    rw [hJr]
  show Jr ⟨j.castSucc, α⟩ x - ∑ a ∈ terms,
    Complex.exp (-(a : ℂ) * Complex.exp (Jl x)) * Jr (PacketLabel.child j α a) x = 0
  rw [hterms, Finset.sum_singleton]
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul,
    hJrP, hJrC, hc, sub_self]

/-- Input-leaf term alignment (explicit subterm): over the entry tree the
derived truncation selects the same terms as the input plan truncation,
once cutoffs agree. Used at induction leaves. -/
theorem inputTerms_eq {R : PacketRequest m n k b} (e : Fin s) (t : TransitionRequest m)
    (Tq : PrefixTruncation (polyRawFamily A (PacketPolynomial.input e)).tree
      t.sign t.band t.prefixValues t.budget)
    (ht' : t ∈ (((A.data e).plan R).working.transitions))
    (hcut : Tq.cutoff = ((((A.data e).plan R).truncation t ht').cutoff)) :
    Tq.terms = ((((A.data e).plan R).truncation t ht').terms) := by
  have htree : (polyRawFamily A (PacketPolynomial.input e)).tree = (A.core e).tree := rfl
  apply Finset.ext
  intro a
  rw [Tq.exact_terms, ((((A.data e).plan R).truncation t ht').exact_terms)]
  rw [hcut]
  exact Iff.rfl

/-- A finite product of ambient functions is differentiable when each
factor is. -/
theorem differentiableAt_list_prod {d : ℕ} (L : List (ComplexSpace d → ℂ))
    (x : ComplexSpace d) (h : ∀ F ∈ L, DifferentiableAt ℝ F x) :
    DifferentiableAt ℝ (fun y => (L.map fun F => F y).prod) x := by
  induction L with
  | nil => simp
  | cons F L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h F List.mem_cons_self).mul
      (ih (fun F hF => h F (List.mem_cons_of_mem _ hF)))

/-- Factoring a constant out of a mapped list sum. -/
theorem list_sum_map_mul_left {α : Type*} (l : List α) (a : ℂ) (f : α → ℂ) :
    ((l.map fun v => a * f v).sum) = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [mul_add, ih]

/-- Factoring a constant on the right out of a mapped list sum. -/
theorem list_sum_map_mul_right {α : Type*} (l : List α) (f : α → ℂ) (b : ℂ) :
    ((l.map f).sum) * b = ((l.map fun v => f v * b).sum) := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [add_mul, ih]

/-- Pointwise-equal mapped sums are equal. -/
theorem list_sum_congr {α β : Type*} [AddCommMonoid β] (l : List α) (f g : α → β)
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 : f a = g a := h a (by simp)
    have h2 : (l.map f).sum = (l.map g).sum :=
      ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, h1, h2]

/-- Leibniz splitting of a jet-word product under one more derivative:
differentiating `Π J` in direction `s₀` distributes over the factors,
extending one word each. -/
def expJetSplit {d : ℕ} (s₀ : ComplexDerivativeSlot d) :
    List (List (ComplexDerivativeSlot d)) → List (List (List (ComplexDerivativeSlot d)))
  | [] => []
  | u :: us => ((s₀ :: u) :: us) :: ((expJetSplit s₀ us).map fun rest => u :: rest)

/-- Explicit Faà normal form for exp-jets: `cIJ w (exp∘h)` equals the
evaluation below times `exp∘h`, with h-independent coefficients/words. -/
def expJetForm {d : ℕ} : List (ComplexDerivativeSlot d) →
    List (ℂ × List (List (ComplexDerivativeSlot d)))
  | [] => [(1, [])]
  | s₀ :: ss => (expJetForm ss).flatMap fun (c, us) =>
      ((expJetSplit s₀ us).map fun vs => (c, vs)) ++ [(c, us ++ [[s₀]])]

/-- Evaluation of the Faà normal form against jet values. -/
def expJetEval {d : ℕ} (terms : List (ℂ × List (List (ComplexDerivativeSlot d))))
    (h : ComplexSpace d → ℂ) (x : ComplexSpace d) : ℂ :=
  ((terms.map fun (c, us) => c * ((us.map fun u => complexIndependentJet u h x).prod)).sum)

/-- The summand of the Faà expansion as an indexed family (one function per
coefficient/word-list pair). -/
def expJetSummand {d : ℕ} (h : ComplexSpace d → ℂ)
    (p : ℂ × List (List (ComplexDerivativeSlot d))) : ComplexSpace d → ℂ :=
  fun y => match p with
    | (c, us) => c * (((us.map fun u => complexIndependentJet u h y).prod) * Complex.exp (h y))

/-- Evaluation distributes over the outer exponential factor. -/
theorem expJetEval_mul_exp {d : ℕ} (terms : List (ℂ × List (List (ComplexDerivativeSlot d))))
    (h : ComplexSpace d → ℂ) (y : ComplexSpace d) :
    expJetEval terms h y * Complex.exp (h y) =
      ((terms.map fun (c, us) => c * (((us.map fun u => complexIndependentJet u h y).prod) * Complex.exp (h y))).sum) := by
  unfold expJetEval
  rw [list_sum_map_mul_right]
  apply list_sum_congr
  intro p _
  obtain ⟨c, us⟩ := p
  ring

/-- Flat-map sums split over the outer list. -/
theorem list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = ((l.map fun a => (f a).sum).sum) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Evaluation distributes over flatMap. -/
theorem expJetEval_flatMap {d : ℕ} (l : List (ℂ × List (List (ComplexDerivativeSlot d))))
    (f : ℂ × List (List (ComplexDerivativeSlot d)) → List (ℂ × List (List (ComplexDerivativeSlot d))))
    (h : ComplexSpace d → ℂ) (x : ComplexSpace d) :
    expJetEval (l.flatMap f) h x = ((l.map fun a => expJetEval (f a) h x).sum) := by
  unfold expJetEval
  rw [List.map_flatMap, list_sum_flatMap]
/-- A finite product of jet-values is differentiable (single-map form). -/
theorem differentiableAt_list_prod_single {d : ℕ}
    (us : List (List (ComplexDerivativeSlot d))) (h : ComplexSpace d → ℂ)
    (x : ComplexSpace d)
    (hh : ∀ u ∈ us, DifferentiableAt ℝ (complexIndependentJet u h) x) :
    DifferentiableAt ℝ (fun y => ((us.map fun u => complexIndependentJet u h y).prod)) x := by
  induction us with
  | nil => simp
  | cons u us ih =>
    have h1 : DifferentiableAt ℝ (complexIndependentJet u h) x :=
      hh u (by simp)
    have h2 : DifferentiableAt ℝ (fun y => ((us.map fun u => complexIndependentJet u h y).prod)) x :=
      ih (fun v hv => hh v (by simp [hv]))
    have heq : (fun y => (((u :: us).map fun u => complexIndependentJet u h y).prod))
        = (fun y => complexIndependentJet u h y * ((us.map fun u => complexIndependentJet u h y).prod)) := by
      funext y
      simp only [List.map_cons, List.prod_cons]
    rw [heq]
    exact h1.mul h2

/-- Jets respect eventual equality (locality): agreement near `x` gives
equal jets at `x`. Needed to transport jet identities through EqOn. -/
theorem complexIndependentJet_eventuallyEq {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (f g : ComplexSpace d → ℂ) (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hf : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u f) y)
    (h : ∀ y ∈ D, f y = g y) :
    ∀ x ∈ D, complexIndependentJet w f x = complexIndependentJet w g x := by
  induction w with
  | nil => intro x hx; exact h x hx
  | cons slot rest ih =>
    intro x hx
    have h1 : HasFDerivAt (complexIndependentJet rest f)
        (fderiv ℝ (complexIndependentJet rest f) x) x :=
      (hf rest x hx).hasFDerivAt
    have heq : (complexIndependentJet rest f) =ᶠ[𝓝 x] (complexIndependentJet rest g) := by
      filter_upwards [hD.mem_nhds hx] with y hy
      exact ih y hy
    have h2 := h1.congr_of_eventuallyEq heq.symm
    have h3 : fderiv ℝ (complexIndependentJet rest g) x
        = fderiv ℝ (complexIndependentJet rest f) x := h2.fderiv
    show fderiv ℝ _ x (Pi.single slot.1 (if slot.2 then Complex.I else 1)) =
      fderiv ℝ _ x (Pi.single slot.1 (if slot.2 then Complex.I else 1))
    rw [h3]

/-- fderiv of a jet-word product times an exponential: Leibniz over the
factors plus the outer-exp chain factor (which appends `[s₀]`). -/
theorem fderiv_prod_jetSplit {d : ℕ} (s₀ : ComplexDerivativeSlot d)
    (us : List (List (ComplexDerivativeSlot d))) (h : ComplexSpace d → ℂ)
    (D : Set (ComplexSpace d)) (_hD : IsOpen D)
    (hh : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u h) y) :
    ∀ x ∈ D, fderiv ℝ (fun y => ((us.map fun u => complexIndependentJet u h y).prod) *
      Complex.exp (h y)) x (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) =
      (((expJetSplit s₀ us).map fun vs => ((vs.map fun u => complexIndependentJet u h x).prod)).sum
        + ((us.map fun u => complexIndependentJet u h x).prod) * complexIndependentJet [s₀] h x) *
      Complex.exp (h x) := by
  intro x hx
  induction us with
  | nil =>
    simp only [List.map_nil, List.prod_nil, expJetSplit, List.map_nil, List.sum_nil,
      zero_add, one_mul]
    have hexp : HasFDerivAt (fun y => Complex.exp (h y))
        ((Complex.exp (h x)) • fderiv ℝ h x) x :=
      ((hh [] x hx).hasFDerivAt).cexp
    have hJ : fderiv ℝ h x (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) =
        complexIndependentJet [s₀] h x := rfl
    rw [hexp.fderiv, smul_apply, smul_eq_mul, hJ, mul_comm]
  | cons u us ih =>
    have hJu : DifferentiableAt ℝ (fun y => complexIndependentJet u h y) x := hh u x hx
    have hrest : DifferentiableAt ℝ
        (fun y => ((us.map fun u => complexIndependentJet u h y).prod) *
          Complex.exp (h y)) x :=
      ((differentiableAt_list_prod_single us h x (fun u _ => hh u x hx)).mul
        (((hh [] x hx).hasFDerivAt.cexp).differentiableAt))
    have hassoc : (fun y => (((u :: us).map fun u => complexIndependentJet u h y).prod) *
        Complex.exp (h y)) =
        ((fun y => complexIndependentJet u h y) * fun y => (((us.map fun u => complexIndependentJet u h y).prod) * Complex.exp (h y))) := by
      funext y
      simp only [List.map_cons, List.prod_cons, Pi.mul_apply, mul_assoc]
    have hmul := fderiv_mul hJu hrest
    have hcons : fderiv ℝ (fun y => complexIndependentJet u h y) x
        (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) =
        complexIndependentJet (s₀ :: u) h x := rfl
    rw [hassoc, hmul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [hcons, ih]
    simp only [expJetSplit, List.map_cons, List.map_map, List.prod_cons, List.sum_cons,
      list_sum_map_mul_left, Function.comp_def, mul_assoc]
    ring

/-- Faà closed form: exp-jets expand into the explicit normal form applied
to inner jets, times the exponential. -/
theorem expJetForm_correct {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (h : ComplexSpace d → ℂ) (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hh : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u h) y) :
    ∀ x ∈ D, complexIndependentJet w (fun y => Complex.exp (h y)) x =
      expJetEval (expJetForm w) h x * Complex.exp (h x) := by
  intro x hx
  induction w generalizing x with
  | nil =>
    simp only [complexIndependentJet, expJetForm, expJetEval, List.map_cons,
      List.map_nil, List.prod_nil, mul_one, one_mul, List.sum_cons, List.sum_nil,
      add_zero]
  | cons s₀ ss ih =>
    have hss : ∀ y ∈ D, complexIndependentJet ss (fun y => Complex.exp (h y)) y =
        expJetEval (expJetForm ss) h y * Complex.exp (h y) :=
      fun y hy => ih y hy
    have heq : (fun y => expJetEval (expJetForm ss) h y * Complex.exp (h y)) =ᶠ[𝓝 x]
        complexIndependentJet ss (fun y => Complex.exp (h y)) := by
      filter_upwards [hD.mem_nhds hx] with y hy
      exact (hss y hy).symm
    have hdiffF : ∀ a ∈ expJetForm ss, DifferentiableAt ℝ (expJetSummand h a) x := by
      intro a ha
      obtain ⟨c, us⟩ := a
      show DifferentiableAt ℝ
        (fun y => c * (((us.map fun u => complexIndependentJet u h y).prod) * Complex.exp (h y))) x
      apply DifferentiableAt.const_mul
      exact ((differentiableAt_list_prod_single us h x (fun u _ => hh u x hx)).mul
        (((hh [] x hx).hasFDerivAt.cexp).differentiableAt))
    have hG : (fun y => expJetEval (expJetForm ss) h y * Complex.exp (h y)) =
        (fun y => (((expJetForm ss).map fun a => expJetSummand h a y).sum)) := by
      funext y
      rw [expJetEval_mul_exp]
      apply list_sum_congr
      intro p _
      obtain ⟨c, us⟩ := p
      rfl
    have hE : DifferentiableAt ℝ (fun y => expJetEval (expJetForm ss) h y * Complex.exp (h y)) x := by
      rw [hG]
      exact differentiableAt_list_sum_indexed (expJetForm ss) (expJetSummand h) _ hdiffF
    have hLHS : complexIndependentJet (s₀ :: ss) (fun y => Complex.exp (h y)) x =
        fderiv ℝ (fun y => expJetEval (expJetForm ss) h y * Complex.exp (h y)) x
          (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) := by
      have h1 : complexIndependentJet (s₀ :: ss) (fun y => Complex.exp (h y)) x =
          fderiv ℝ (complexIndependentJet ss (fun y => Complex.exp (h y))) x
            (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) := rfl
      rw [h1, ((hE.hasFDerivAt).congr_of_eventuallyEq heq.symm).fderiv]
    have hterm : ∀ (c : ℂ) (us : List (List (ComplexDerivativeSlot d))),
        fderiv ℝ (fun y => expJetSummand h (c, us) y) x (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) =
        ((c * (((expJetSplit s₀ us).map fun vs => ((vs.map fun u => complexIndependentJet u h x).prod)).sum))
          + c * (((us.map fun u => complexIndependentJet u h x).prod) * complexIndependentJet [s₀] h x)) * Complex.exp (h x) := by
      intro c us
      have hP : DifferentiableAt ℝ (fun y => ((us.map fun u => complexIndependentJet u h y).prod) * Complex.exp (h y)) x :=
        ((differentiableAt_list_prod_single us h x (fun u _ => hh u x hx)).mul
          (((hh [] x hx).hasFDerivAt.cexp).differentiableAt))
      show fderiv ℝ (fun y => c * (((us.map fun u => complexIndependentJet u h y).prod) * Complex.exp (h y)))
        x (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) = _
      rw [fderiv_const_mul hP, smul_apply, fderiv_prod_jetSplit s₀ us h D hD hh x hx,
        smul_eq_mul, ← mul_assoc, mul_add]
    have hRHS : expJetEval (expJetForm (s₀ :: ss)) h x * Complex.exp (h x) =
        ((((expJetForm ss).map fun (c, us) => (((expJetSplit s₀ us).map fun vs => c * ((vs.map fun u => complexIndependentJet u h x).prod)).sum) + c * (((us.map fun u => complexIndependentJet u h x).prod) * complexIndependentJet [s₀] h x))).sum) * Complex.exp (h x) := by
      rw [show expJetForm (s₀ :: ss) = (expJetForm ss).flatMap (fun (c, us) => ((expJetSplit s₀ us).map fun vs => (c, vs)) ++ [(c, us ++ [[s₀]])]) from rfl, expJetEval_flatMap]
      congr 1
      apply list_sum_congr
      intro p hp
      obtain ⟨c, us⟩ := p
      simp only [expJetEval, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.prod_append, List.prod_cons, List.prod_nil, mul_one, Function.comp_def, List.map_map]
    have hdist : fderiv ℝ (fun y => (((expJetForm ss).map fun a => expJetSummand h a y).sum)) x
        (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) =
        (((expJetForm ss).map fun a => fderiv ℝ (fun y => expJetSummand h a y) x
          (Pi.single s₀.1 (if s₀.2 then Complex.I else 1))).sum) :=
      fderiv_list_sum_indexed (expJetForm ss) (expJetSummand h) _ _ (fun a ha => hdiffF a ha)
    rw [hLHS, hG, hdist, hRHS, list_sum_map_mul_right]
    apply list_sum_congr
    intro p hp
    obtain ⟨c, us⟩ := p
    show fderiv ℝ (fun y => expJetSummand h (c, us) y) x (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) =
      ((((expJetSplit s₀ us).map fun vs => c * ((vs.map fun u => complexIndependentJet u h x).prod)).sum) +
        c * (((us.map fun u => complexIndependentJet u h x).prod) * complexIndependentJet [s₀] h x)) * Complex.exp (h x)
    rw [hterm c us, list_sum_map_mul_left]

/-- Evaluation of a finite formula sum is the sum of evaluations. -/
theorem packetFormula_eval_sum (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (fs : List (PacketFormula C)) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    show f.eval v x + (PacketFormula.sum fs).eval v x
      = ((f :: fs).map fun g => g.eval v x).sum
    rw [ih, List.map_cons, List.sum_cons]

/-- The transition formula evaluates to parent minus the truncated
children with exponential weights (list-sum form). -/
theorem transition_eval_eq (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (j : Fin m) (α : Space j.val) (l : List ℝ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign j α l).eval v x =
      v (.raw sign ⟨j.castSucc, α⟩) x -
        ((l.map fun (a : ℝ) => Complex.exp (-(a : ℂ) * Complex.exp (v (.logarithm sign j j) x)) *
          v (.raw sign (PacketLabel.child j α a)) x).sum) := by
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.eval, packetFormula_eval_sum, List.map_map, Function.comp_def,
    neg_one_mul, sub_eq_add_neg]

/-- Jets of a parent-minus-finset-sum remainder split into the parent jet
minus the summed jets (finsum-based; needs no separate neg/list rules). -/
theorem remainder_jet_expand {d : ℕ} (P : ComplexSpace d → ℂ) (S : Finset ℝ)
    (F : ℝ → ComplexSpace d → ℂ) (w : List (ComplexDerivativeSlot d))
    (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hP : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u P) y)
    (hF : ∀ a ∈ S, ∀ u y, y ∈ D →
      DifferentiableAt ℝ (complexIndependentJet u (F a)) y) :
    ∀ x ∈ D, complexIndependentJet w (fun x => P x - ∑ a ∈ S, F a x) x
      = complexIndependentJet w P x - ∑ a ∈ S, complexIndependentJet w (F a) x := by
  induction w with
  | nil => intro x _; rfl
  | cons slot rest ih =>
    intro x hx
    have hnear : complexIndependentJet rest (fun x => P x - ∑ a ∈ S, F a x)
        =ᶠ[𝓝 x] fun y =>
          complexIndependentJet rest P y - ∑ a ∈ S, complexIndependentJet rest (F a) y := by
      filter_upwards [hD.mem_nhds hx] with y hy
      exact ih y hy
    have hPd : DifferentiableAt ℝ (complexIndependentJet rest P) x :=
      hP rest x hx
    have hSd' : DifferentiableAt ℝ
        (fun y => ∑ a ∈ S, complexIndependentJet rest (F a) y) x :=
      DifferentiableAt.fun_sum (fun a ha => hF a ha rest x hx)
    have hFdiff : ∀ a ∈ S, DifferentiableAt ℝ (complexIndependentJet rest (F a)) x :=
      fun a ha => hF a ha rest x hx
    rw [show complexIndependentJet (slot :: rest) (fun x => P x - ∑ a ∈ S, F a x) x
        = fderiv ℝ (complexIndependentJet rest (fun x => P x - ∑ a ∈ S, F a x)) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1)) from rfl,
      hnear.fderiv_eq,
      show (fun y => complexIndependentJet rest P y - ∑ a ∈ S, complexIndependentJet rest (F a) y)
        = ((complexIndependentJet rest P) - (fun y => ∑ a ∈ S, complexIndependentJet rest (F a) y))
        from rfl,
      fderiv_sub hPd hSd', sub_apply, fderiv_fun_sum hFdiff]
    congr 1
    exact sum_apply _ _ _

/-- Jets factor through a constant multiplier. -/
theorem complexIndependentJet_const_mul {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (c : ℂ) (f : ComplexSpace d → ℂ) (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hcf : ∀ u y, y ∈ D → DifferentiableAt ℝ
      (complexIndependentJet u (fun y => c * f y)) y)
    (hf : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u f) y) :
    ∀ x ∈ D, complexIndependentJet w (fun y => c * f y) x
      = c * complexIndependentJet w f x := by
  induction w with
  | nil => intro x _; rfl
  | cons s₀ ss ih =>
    intro x hx
    have heq : complexIndependentJet ss (fun y => c * f y)
        =ᶠ[𝓝 x] fun y => c * complexIndependentJet ss f y := by
      filter_upwards [hD.mem_nhds hx] with y hy using ih y hy
    have key : fderiv ℝ (complexIndependentJet ss (fun y => c * f y)) x
        = fderiv ℝ (fun y => c * complexIndependentJet ss f y) x :=
      ((((hcf ss x hx).hasFDerivAt).congr_of_eventuallyEq heq.symm).fderiv).symm
    show fderiv ℝ (complexIndependentJet ss (fun y => c * f y)) x
        (Pi.single s₀.1 (if s₀.2 then Complex.I else 1))
      = c * complexIndependentJet (s₀ :: ss) f x
    rw [key, fderiv_const_mul (hf ss x hx), smul_apply, smul_eq_mul]
    simp only [complexIndependentJet]

/-- Leibniz-split word lists lie below the lengthened word. -/
theorem expJetSplit_mem_sublist {d : ℕ} (s₀ : ComplexDerivativeSlot d)
    (ss : List (ComplexDerivativeSlot d)) :
    ∀ (us : List (List (ComplexDerivativeSlot d)))
      (vs : List (List (ComplexDerivativeSlot d))),
      vs ∈ expJetSplit s₀ us → (∀ u₀ ∈ us, u₀.Sublist ss) →
      ∀ u ∈ vs, u.Sublist (s₀ :: ss) := by
  intro us
  induction us with
  | nil =>
    intro vs hvs hus u hu
    simp only [expJetSplit, List.mem_nil_iff] at hvs
  | cons u₀ us ih =>
    intro vs hvs hus u hu
    simp only [expJetSplit, List.mem_cons, List.mem_map] at hvs
    obtain (rfl | ⟨rest, hrest, rfl⟩) := hvs
    · simp only [List.mem_cons] at hu
      obtain (rfl | hmem) := hu
      · exact (hus u₀ List.mem_cons_self).cons_cons s₀
      · exact (hus u (List.mem_cons_of_mem _ hmem)).cons _
    · simp only [List.mem_cons] at hu
      obtain (huEq | hmem) := hu
      · rw [huEq]
        exact (hus u₀ List.mem_cons_self).cons _
      · exact ih rest hrest (fun u' h' => hus u' (List.mem_cons_of_mem _ h'))
          u hmem

/-- Faà normal-form words are sublists of the queried word. -/
theorem expJetForm_mem_sublist {d : ℕ} :
    ∀ (w : List (ComplexDerivativeSlot d))
      (p : ℂ × List (List (ComplexDerivativeSlot d))), p ∈ expJetForm w →
      ∀ u ∈ p.2, u.Sublist w := by
  intro w
  induction w with
  | nil =>
    intro p hp u hu
    simp only [expJetForm, List.mem_singleton] at hp
    subst hp
    simp at hu
  | cons s₀ ss ih =>
    intro p hp u hu
    simp only [expJetForm, List.mem_flatMap] at hp
    obtain ⟨q, hq, hpq⟩ := hp
    obtain ⟨c, us⟩ := q
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hpq
    obtain (⟨vs, hvs, hvsP⟩ | hsing) := hpq
    · subst hvsP
      simp only at hu
      exact expJetSplit_mem_sublist s₀ ss us vs hvs
        (fun u' hu' => ih (c, us) hq u' hu') u hu
    · subst hsing
      simp only [List.mem_append, List.mem_singleton] at hu
      obtain (hmem | hlast) := hu
      · exact (ih (c, us) hq u hmem).cons _
      · subst hlast
        exact (List.nil_sublist ss).cons_cons s₀

/-- Exponential weights with jet-agreeing logarithms have equal jets
(double Faà: outer weights from inner-log jets, inner exp-jets from
log jets; all through h-independent normal forms). -/
theorem weight_jet_congr {d : ℕ} (Jl₁ Jl₂ : ComplexSpace d → ℂ) (a : ℝ)
    (w : List (ComplexDerivativeSlot d)) (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (x : ComplexSpace d) (hx : x ∈ D)
    (dJl₁ : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u Jl₁) y)
    (dJl₂ : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u Jl₂) y)
    (he₁ : ∀ u y, y ∈ D → DifferentiableAt ℝ
      (complexIndependentJet u (fun z => Complex.exp (Jl₁ z))) y)
    (he₂ : ∀ u y, y ∈ D → DifferentiableAt ℝ
      (complexIndependentJet u (fun z => Complex.exp (Jl₂ z))) y)
    (dh₁ : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u
      (fun z => -(a : ℂ) * Complex.exp (Jl₁ z))) y)
    (dh₂ : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u
      (fun z => -(a : ℂ) * Complex.exp (Jl₂ z))) y)
    (hJl : ∀ u, u.Sublist w →
      complexIndependentJet u Jl₁ x = complexIndependentJet u Jl₂ x) :
    complexIndependentJet w (fun y => Complex.exp (-(a : ℂ) * Complex.exp (Jl₁ y))) x
      = complexIndependentJet w
          (fun y => Complex.exp (-(a : ℂ) * Complex.exp (Jl₂ y))) x := by
  have hprod : ∀ (us : List (List (ComplexDerivativeSlot d)))
      (hus : ∀ u' ∈ us, complexIndependentJet u' Jl₁ x
        = complexIndependentJet u' Jl₂ x),
      ((us.map fun u' => complexIndependentJet u' Jl₁ x).prod)
        = ((us.map fun u' => complexIndependentJet u' Jl₂ x).prod) := by
    intro us hus
    induction us with
    | nil => rfl
    | cons u₀ us ih =>
      simp only [List.map_cons, List.prod_cons, hus u₀ List.mem_cons_self,
        ih (fun u' h => hus u' (List.mem_cons_of_mem _ h))]
  have hjl0 : Jl₁ x = Jl₂ x := hJl [] (List.nil_sublist _)
  have hexpJl : Complex.exp (Jl₁ x) = Complex.exp (Jl₂ x) := by
    rw [hjl0]
  have hE : ∀ u, u.Sublist w →
      complexIndependentJet u (fun y => Complex.exp (Jl₁ y)) x
        = complexIndependentJet u (fun y => Complex.exp (Jl₂ y)) x := by
    intro u hu
    have e1 := expJetForm_correct u Jl₁ D hD dJl₁ x hx
    have e2 := expJetForm_correct u Jl₂ D hD dJl₂ x hx
    rw [e1, e2, hexpJl]
    congr 1
    show ((expJetForm u).map fun (c, us) => c *
        ((us.map fun u' => complexIndependentJet u' Jl₁ x).prod)).sum
      = ((expJetForm u).map fun (c, us) => c *
        ((us.map fun u' => complexIndependentJet u' Jl₂ x).prod)).sum
    apply list_sum_congr
    intro p hp
    obtain ⟨c, us⟩ := p
    show c * ((us.map fun u' => complexIndependentJet u' Jl₁ x).prod)
      = c * ((us.map fun u' => complexIndependentJet u' Jl₂ x).prod)
    rw [hprod us (fun u' hu' => hJl u' ((expJetForm_mem_sublist u (c, us) hp u' hu').trans hu))]
  have hH : ∀ u, u.Sublist w →
      complexIndependentJet u (fun z => -(a : ℂ) * Complex.exp (Jl₁ z)) x
        = complexIndependentJet u (fun z => -(a : ℂ) * Complex.exp (Jl₂ z)) x := by
    intro u hu
    have c1 := complexIndependentJet_const_mul u (-(a : ℂ))
      (fun y => Complex.exp (Jl₁ y)) D hD dh₁ he₁ x hx
    have c2 := complexIndependentJet_const_mul u (-(a : ℂ))
      (fun y => Complex.exp (Jl₂ y)) D hD dh₂ he₂ x hx
    rw [c1, c2, hE u hu]
  have o1 := expJetForm_correct w (fun z => -(a : ℂ) * Complex.exp (Jl₁ z)) D hD dh₁ x hx
  have o2 := expJetForm_correct w (fun z => -(a : ℂ) * Complex.exp (Jl₂ z)) D hD dh₂ x hx
  have hexph : Complex.exp (-(a : ℂ) * Complex.exp (Jl₁ x))
      = Complex.exp (-(a : ℂ) * Complex.exp (Jl₂ x)) := by
    rw [hexpJl]
  have hprodH : ∀ (us : List (List (ComplexDerivativeSlot d)))
      (hus : ∀ u' ∈ us, complexIndependentJet u'
        (fun z => -(a : ℂ) * Complex.exp (Jl₁ z)) x
        = complexIndependentJet u'
        (fun z => -(a : ℂ) * Complex.exp (Jl₂ z)) x),
      ((us.map fun u' => complexIndependentJet u'
        (fun z => -(a : ℂ) * Complex.exp (Jl₁ z)) x).prod)
        = ((us.map fun u' => complexIndependentJet u'
        (fun z => -(a : ℂ) * Complex.exp (Jl₂ z)) x).prod) := by
    intro us hus
    induction us with
    | nil => rfl
    | cons u₀ us ih =>
      simp only [List.map_cons, List.prod_cons, hus u₀ List.mem_cons_self,
        ih (fun u' h => hus u' (List.mem_cons_of_mem _ h))]
  rw [o1, o2, hexph]
  congr 1
  show ((expJetForm w).map fun (c, us) => c *
      ((us.map fun u' => complexIndependentJet u'
        (fun z => -(a : ℂ) * Complex.exp (Jl₁ z)) x).prod)).sum
    = ((expJetForm w).map fun (c, us) => c *
      ((us.map fun u' => complexIndependentJet u'
        (fun z => -(a : ℂ) * Complex.exp (Jl₂ z)) x).prod)).sum
  apply list_sum_congr
  intro p hp
  obtain ⟨c, us⟩ := p
  show c * ((us.map fun u' => complexIndependentJet u'
      (fun z => -(a : ℂ) * Complex.exp (Jl₁ z)) x).prod)
    = c * ((us.map fun u' => complexIndependentJet u'
      (fun z => -(a : ℂ) * Complex.exp (Jl₂ z)) x).prod)
  rw [hprodH us (fun u' hu' => hH u' (expJetForm_mem_sublist w (c, us) hp u' hu'))]

/-- Narrowed background-join transfer: shared background functions, so the
ambient input response bound applies once collar coverage, lift/input
agreement and bounds-Ready transport are in place. -/
theorem narrowedUniformBackgroundJoin (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) (sign : Bool) (j : Fin m) (h : j.val + 1 < m) (l : Fin m) (z : ℂ)
    (hzCol : z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
      sign j).collar)
    (hread : (commonThreshold plan D compat seeds Qeval inputs).Ready
      (seeds.test i).path z.re) :
    ‖((narrowedQEval plan D compat seeds Qeval inputs narrow i).background sign j l).jet [] z -
      ((narrowedQEval plan D compat seeds Qeval inputs narrow i).background sign ⟨j.val + 1, h⟩ l).jet [] z‖ ≤
      (inputs.respC.bounds.constant) * Real.exp
        (-(inputs.respC.bounds.joinPrecision) *
          ((narrowedTest plan D compat seeds Qeval inputs narrow i).path.joinCost j z.re)) := by
  have hzdom : z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
      sign j).domain := hzCol.1
  have hre : narrow.start i < z.re := hzdom.1
  have hseedCol : z ∈ ((seeds.test i).geometry.room sign j).collar :=
    raiseStart_collar_sub _ _ (narrow.start_seed i sign j) hzCol
  have hrespCol : z ∈ (((inputs.respC.family.test i).geometry.room sign j).collar) :=
    narrow.cover_Collar_C i sign j z hre hseedCol
  have hReady := commonThreshold_ready_BC plan D compat seeds Qeval inputs i z.re hread
  have hResp := (inputs.respC.bounds).background_join i sign j h l z hrespCol hReady
  have hLiftQ : ∀ (jj : Fin m), ((narrowedQEval plan D compat seeds Qeval inputs narrow i).background
      sign jj l).lift = (Qeval i).lift sign jj := fun jj =>
    (narrowedQEval plan D compat seeds Qeval inputs narrow i).background_lift sign jj l
  have hLiftR : ∀ (jj : Fin m), (((inputs.respC.evaluation i).background sign jj l).lift =
      ((inputs.respC.evaluation i).lift sign jj)) := fun jj =>
    ((inputs.respC.evaluation i).background_lift sign jj l)
  have hL : ∀ (jj : Fin m), ((narrowedQEval plan D compat seeds Qeval inputs narrow i).background
      sign jj l).lift = (((inputs.respC.evaluation i).background sign jj l).lift) := fun jj =>
    ((hLiftQ jj).trans (inputs.liftC i sign jj).symm).trans
      ((inputs.respC.lifts i sign jj).symm.trans (hLiftR jj).symm)
  have hI : ((narrowedTest plan D compat seeds Qeval inputs narrow i).input) =
      (((inputs.respC.family.test i).input)) :=
    narrowedInput_eq_C plan D compat seeds Qeval inputs narrow i
  have hA1 := liftedEvaluation_jet_agree
    ((narrowedQEval plan D compat seeds Qeval inputs narrow i).background sign j l)
    (((inputs.respC.evaluation i).background sign j l)) (hL j) hI z hzdom hrespCol.1 []
  have hovN : z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
      sign ⟨j.val + 1, h⟩).domain :=
    (narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.entering_overlap
      sign ⟨j.val + 1, h⟩ (Nat.succ_pos _) hzCol
  have hovR : z ∈ (((inputs.respC.family.test i).geometry.room sign ⟨j.val + 1, h⟩).domain) :=
    ((inputs.respC.family.test i).geometry.entering_overlap sign ⟨j.val + 1, h⟩
      (Nat.succ_pos _) hrespCol)
  have hA2 := liftedEvaluation_jet_agree
    ((narrowedQEval plan D compat seeds Qeval inputs narrow i).background sign ⟨j.val + 1, h⟩ l)
    (((inputs.respC.evaluation i).background sign ⟨j.val + 1, h⟩ l)) (hL ⟨j.val + 1, h⟩) hI z
    hovN hovR []
  have hreflog : (((inputs.respC.family.test i).path).referenceLog)
      = ((seeds.test i).path).referenceLog := by
    obtain ⟨_, hrefeq, _, _, _, _⟩ := inputs.respC.same_inputs i
    have h2 : (((transportedCFamily plan D compat seeds).test i).path).referenceLog
        = ((seeds.test i).path).referenceLog := rfl
    exact hrefeq.symm.trans h2
  have hjoin : ((narrowedTest plan D compat seeds Qeval inputs narrow i).path.joinCost j z.re) =
      (((inputs.respC.family.test i).path.joinCost j z.re)) := by
    show ((seeds.test i).path.joinCost j z.re) = _
    simp only [FreePath.joinCost, FreePath.scale, FreePath.rate, hreflog]
  rw [hA1, hA2, hjoin]
  exact hResp

/-- Narrowed background-fringe transfer (same shape as the collar case). -/
theorem narrowedUniformBackgroundFringe (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι) (sign : Bool) (j : Fin m) (h : j.val + 1 < m) (l : Fin m) (z : ℂ)
    (hzFr : z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
      sign j).fringe)
    (hread : (commonThreshold plan D compat seeds Qeval inputs).Ready
      (seeds.test i).path z.re) :
    ‖((narrowedQEval plan D compat seeds Qeval inputs narrow i).background sign j l).jet [] z -
      ((narrowedQEval plan D compat seeds Qeval inputs narrow i).background sign ⟨j.val + 1, h⟩ l).jet [] z‖ ≤
      (inputs.respC.bounds.constant) * Real.exp
        (-(inputs.respC.bounds.fringePrecision) *
          ((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination
            sign j).scale j z).re)) := by
  have hzdom : z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
      sign j).domain := hzFr.1
  have hre : narrow.start i < z.re := hzdom.1
  have hseedFr : z ∈ ((seeds.test i).geometry.room sign j).fringe :=
    raiseStart_fringe_sub _ _ (narrow.start_seed i sign j) hzFr
  have hrespFr : z ∈ (((inputs.respC.family.test i).geometry.room sign j).fringe) :=
    narrow.cover_Fringe_C i sign j z hre hseedFr
  have hReady := commonThreshold_ready_BC plan D compat seeds Qeval inputs i z.re hread
  have hResp := (inputs.respC.bounds).background_fringe i sign j h l z hrespFr hReady
  have hLiftQ : ∀ (jj : Fin m), ((narrowedQEval plan D compat seeds Qeval inputs narrow i).background
      sign jj l).lift = (Qeval i).lift sign jj := fun jj =>
    (narrowedQEval plan D compat seeds Qeval inputs narrow i).background_lift sign jj l
  have hLiftR : ∀ (jj : Fin m), (((inputs.respC.evaluation i).background sign jj l).lift =
      ((inputs.respC.evaluation i).lift sign jj)) := fun jj =>
    ((inputs.respC.evaluation i).background_lift sign jj l)
  have hL : ∀ (jj : Fin m), ((narrowedQEval plan D compat seeds Qeval inputs narrow i).background
      sign jj l).lift = (((inputs.respC.evaluation i).background sign jj l).lift) := fun jj =>
    ((hLiftQ jj).trans (inputs.liftC i sign jj).symm).trans
      ((inputs.respC.lifts i sign jj).symm.trans (hLiftR jj).symm)
  have hI : ((narrowedTest plan D compat seeds Qeval inputs narrow i).input) =
      (((inputs.respC.family.test i).input)) :=
    narrowedInput_eq_C plan D compat seeds Qeval inputs narrow i
  have hA1 := liftedEvaluation_jet_agree
    ((narrowedQEval plan D compat seeds Qeval inputs narrow i).background sign j l)
    (((inputs.respC.evaluation i).background sign j l)) (hL j) hI z hzdom hrespFr.1 []
  have hovN : z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
      sign ⟨j.val + 1, h⟩).domain :=
    (narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.fringe_overlap
      sign j h hzFr
  have hovR : z ∈ (((inputs.respC.family.test i).geometry.room sign ⟨j.val + 1, h⟩).domain) :=
    ((inputs.respC.family.test i).geometry.fringe_overlap sign j h hrespFr)
  have hA2 := liftedEvaluation_jet_agree
    ((narrowedQEval plan D compat seeds Qeval inputs narrow i).background sign ⟨j.val + 1, h⟩ l)
    (((inputs.respC.evaluation i).background sign ⟨j.val + 1, h⟩ l)) (hL ⟨j.val + 1, h⟩) hI z
    hovN hovR []
  have hS : ((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination
      sign j).scale j z).re) =
      ((((inputs.respC.family.test i).geometry.determination sign j).scale j z).re) :=
    narrowedDeterminationScale_agree plan D compat seeds Qeval inputs narrow i sign j z hzdom
  rw [hA1, hA2, hS]
  exact hResp


/-- The raw uniform constant is nonnegative. -/
theorem hybridQRawConst_nonneg (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (i : ι) (Nf : ℝ) (hNf0 : 0 ≤ Nf) :
    0 ≤ hybridQRawConst plan D compat seeds Qeval inputs i Nf := by
  have hA1nn : 0 ≤ ∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁| :=
    Finset.sum_nonneg (fun kk _ => abs_nonneg _)
  have hA0nn : ∀ jj : Fin m, 0 ≤ ∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂ + (inputs.respIn kk).bounds.constant * ((((inputs.respIn kk).family.test i).path.enteringExceptional jj))| :=
    fun jj => Finset.sum_nonneg (fun kk _ => abs_nonneg _)
  have hNsnn : (0 : ℝ) ≤ ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hco1 : 0 ≤ polyRawLogCoeff₁ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p :=
    polyRawLogCoeff₁_nonneg _ _ _ hA1nn hNf0 hNsnn p
  have hco0 : ∀ jj : Fin m, 0 ≤ polyRawLogCoeff₀ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂ + (inputs.respIn kk).bounds.constant * ((((inputs.respIn kk).family.test i).path.enteringExceptional jj))|) Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p :=
    fun jj => polyRawLogCoeff₀_nonneg _ _ _ _ (hA0nn jj) hNf0 hNsnn p
  simp only [hybridQRawConst]
  exact Finset.sum_nonneg (fun jj _ => add_nonneg hco1 (hco0 jj))

/-- The background uniform constant is nonnegative. -/
theorem hybridQBgConst_nonneg (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (i : ι) : 0 ≤ hybridQBgConst plan D compat seeds Qeval inputs i := by
  have hSnn1 : ∀ jj : Fin m, 0 ≤ |(inputs.respC.bounds.constant * inputs.detC.K₁)| :=
    fun _ => abs_nonneg _
  have hSnn2 : ∀ jj : Fin m, 0 ≤ |(inputs.respC.bounds.constant * inputs.detC.K₂) + (inputs.respC.bounds.constant * ((inputs.respC.family.test i).path.enteringExceptional jj))| :=
    fun _ => abs_nonneg _
  simp only [hybridQBgConst]
  exact Finset.sum_nonneg (fun jj _ => add_nonneg (hSnn1 jj) (hSnn2 jj))


/-- The selected common test carries the input and background intervals
needed on this column. The plan lists its main uses before the comparison.
Source: 03-separation.tex:91–172 and 04-calculus.tex:101–127,245–313. -/
theorem hybridSafeColumn (compat : PolyOutputCompatible plan D)
    {R : PacketRequest m n k b} {ι : Type}
    (seeds : ControlledPacketTests F b (plan R).working ι)
    (Qeval : ∀ i, PacketEvaluation (polyPacketCore A p) (seeds.test i))
    (inputs : PolyEstimatesInput plan D compat seeds Qeval)
    (narrow : QCommonNarrowing plan D compat seeds Qeval inputs)
    (i : ι)
    (L : Tag)
    (hL : ∀ (jj : Fin s) (sign' : Bool) (α' : PacketLabel m),
      ((narrowedInputRawIn plan D compat seeds Qeval inputs narrow jj i sign'
        α').lift) = L)
    (Nf : ℝ) (hNf0 : 0 ≤ Nf)
    (hFiber : ∀ (A' B' : RawCoefficientFamily Tag m n k b) (sign : Bool)
      (d : Fin (m + 1)) (μ : Space d.val),
      ((rawProductFiberFinset A' B' sign d μ).card : ℝ) ≤ Nf)
    (QD : Bool → PacketLabel m → Set ℂ)
    (hQDopen : ∀ sign α, IsOpen (QD sign α))
    (hQDsub : ∀ sign α, QD sign α ⊆ qEvalDomain
      (fun e sign' α' => (((inputs.respIn e).evaluation i).domain sign' α')))
    (hQDband : ∀ sign (j : Fin m) (α : Space j.val),
      (sign, ⟨j.castSucc, α⟩) ∈ (plan R).working.labels →
        (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          sign j).domain ⊆ QD sign ⟨j.castSucc, α⟩))
    (hQDuses : ∀ u ∈ (plan R).working.domainUses,
      let region := match u.region with
        | .band => (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          u.sign u.owner).domain)
        | .collar => (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          u.sign u.owner).collar)
        | .fringe => (((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room
          u.sign u.owner).fringe)
      match u.backgroundNode with
      | none => region ⊆ QD u.sign u.label
      | some l => region ⊆ (narrowedQEval plan D compat seeds Qeval inputs narrow i).backgroundRawDomain
          l u.sign u.label)
    (hLQ : ∀ sign j, L = (Qeval i).lift sign j)
    (hLQt : ∀ sign, L = (Qeval i).terminalLift sign)
    (hUsesSub : ∀ u ∈ (plan R).working.domainUses, u ∈ ((D.plan R).working.domainUses))
    (hBgDom : ∀ (sign : Bool) (j : Fin m) (α : Space j.val) (l : Fin m) (z : ℂ), z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room sign j).domain → z ∈ ((Qeval i).backgroundRawDomain l sign ⟨j.castSucc, α⟩) ∧ z ∈ (((inputs.respC.evaluation i).backgroundRawDomain l sign ⟨j.castSucc, α⟩)))
    (hQDom : ∀ (sign : Bool) (j : Fin m) (z : ℂ), z ∈ ((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.room sign j).domain → z ∈ qEvalDomain (fun e sign' α' => (((inputs.respIn e).evaluation i).domain sign' α')))
    (uses : ∀ v ∈ (plan R).working.domainUses, v.backgroundNode = none →
      (v.sign, v.label) ∈ (plan R).working.labels)
    (inputStart : ∀ e, ((inputs.respIn e).family.test i).workingAnchor -
      ((A.data e).plan R).working.backstep ≤ (seeds.test i).workingAnchor - (plan R).working.backstep)
    (baseStart : (inputs.respC.family.test i).workingAnchor - (D.plan R).working.backstep ≤
      (seeds.test i).workingAnchor - (plan R).working.backstep)
    (u : ℝ) :
    SafeColumn (hybridQEval plan D compat seeds Qeval inputs narrow i
      (fun e sign' α' => (((inputs.respIn e).evaluation i).domain sign' α'))
      (fun jj sign' α' => narrowedInputRawIn plan D compat seeds Qeval inputs narrow jj i sign' α') L hL QD hQDopen hQDsub hQDband hQDuses hLQ hLQt)
      (commonThreshold plan D compat seeds Qeval inputs) (((hybridQRawConst plan D compat seeds Qeval inputs i Nf) + 1) + ((hybridQBgConst plan D compat seeds Qeval inputs i) + 1)) u := by
  have hA1nn : 0 ≤ ∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁| :=
    Finset.sum_nonneg (fun kk _ => abs_nonneg _)
  have hA0nn : ∀ jj : Fin m, 0 ≤ ∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂ + (inputs.respIn kk).bounds.constant * ((((inputs.respIn kk).family.test i).path.enteringExceptional jj))| :=
    fun jj => Finset.sum_nonneg (fun kk _ => abs_nonneg _)
  have hNsnn : (0 : ℝ) ≤ ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hco1 : 0 ≤ polyRawLogCoeff₁ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p :=
    polyRawLogCoeff₁_nonneg _ _ _ hA1nn hNf0 hNsnn p
  have hco0 : ∀ jj : Fin m, 0 ≤ polyRawLogCoeff₀ (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₁|) (∑ kk, |(inputs.respIn kk).bounds.constant * (inputs.detIn kk).K₂ + (inputs.respIn kk).bounds.constant * ((((inputs.respIn kk).family.test i).path.enteringExceptional jj))|) Nf ((2 ^ (∑ w' ∈ (plan R).working.derivatives, w'.length) : ℕ) : ℝ) p :=
    fun jj => polyRawLogCoeff₀_nonneg _ _ _ _ (hA0nn jj) hNf0 hNsnn p
  have hSnn1 : ∀ jj : Fin m, 0 ≤ |(inputs.respC.bounds.constant * inputs.detC.K₁)| :=
    fun _ => abs_nonneg _
  have hSnn2 : ∀ jj : Fin m, 0 ≤ |(inputs.respC.bounds.constant * inputs.detC.K₂) + (inputs.respC.bounds.constant * ((inputs.respC.family.test i).path.enteringExceptional jj))| :=
    fun _ => abs_nonneg _
  have hQrawnn : 0 ≤ hybridQRawConst plan D compat seeds Qeval inputs i Nf := by
    simp only [hybridQRawConst]
    exact Finset.sum_nonneg (fun jj _ => add_nonneg hco1 (hco0 jj))
  have hQbgnn : 0 ≤ hybridQBgConst plan D compat seeds Qeval inputs i := by
    simp only [hybridQBgConst]
    exact Finset.sum_nonneg (fun jj _ => add_nonneg (hSnn1 jj) (hSnn2 jj))
  have hKraw : ((hybridQRawConst plan D compat seeds Qeval inputs i Nf) + 1) ≤ ((hybridQRawConst plan D compat seeds Qeval inputs i Nf) + 1) + ((hybridQBgConst plan D compat seeds Qeval inputs i) + 1) := by
    linarith [hQbgnn]
  have hKbg : ((hybridQBgConst plan D compat seeds Qeval inputs i) + 1) ≤ ((hybridQRawConst plan D compat seeds Qeval inputs i Nf) + 1) + ((hybridQBgConst plan D compat seeds Qeval inputs i) + 1) := by
    linarith [hQrawnn]
  let T := narrowedTest plan D compat seeds Qeval inputs narrow i
  have label {sign : Bool} {α : PacketLabel m} {z : ℂ}
      (hd : T.MainDemandAt (plan R).working sign α z) :
      (sign, α) ∈ (plan R).working.labels := by
    rcases hd with ⟨_, _, _, hl, _⟩ | ⟨v, hv, hb, rfl, rfl, _⟩
    · exact hl
    · exact uses v hv hb
  have liftDemand {sign : Bool} {α : PacketLabel m} {l : Fin m} {z : ℂ}
      (hd : T.BackgroundDemandAt (plan R).working l sign α z) :
      (inputs.respC.family.test i).BackgroundDemandAt (D.plan R).working l sign α z := by
    obtain ⟨v, hv, hs, hb, hl, ho, hz⟩ := hd
    refine ⟨v, hUsesSub v hv, hs, hb, hl, ho, ?_⟩
    have late : narrow.start i < z.re := (T.ownerRegion_subset_domain _ _ _ hz).1
    cases hreg : v.region <;> rw [hreg] at hz
    · exact narrow.cover_Below_C i _ _ z late
        ⟨raiseStart_domain_sub _ _ (narrow.start_seed i v.sign v.owner) hz.1, hz.2⟩
    · exact narrow.cover_Collar_C i _ _ z late
        (raiseStart_collar_sub _ _ (narrow.start_seed i v.sign v.owner) hz)
    · exact narrow.cover_Fringe_C i _ _ z late
        (raiseStart_fringe_sub _ _ (narrow.start_seed i v.sign v.owner) hz)
  refine { growth := ?_, entering := ?_, background_growth := ?_, background_entering := ?_ }
  · intro sign j α word hwQ z hzDom hreU hread hd
    have hlabQ := label hd
    have hB := hybridUniformSideGrowth plan D compat seeds Qeval inputs narrow i L hL Nf hNf0 hFiber QD hQDopen hQDsub hQDband hQDuses hLQ hLQt z (hQDom sign j z (BandRoom.belowSide_subset_domain _ hzDom)) sign j α word hlabQ hwQ hzDom (((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination sign j).scale j z).re)) rfl
      (fun e => (inputStart e).trans hread.1) hread.2
    have hSmem : z ∈ ((seeds.test i).geometry.room sign j).domain :=
      raiseStart_domain_sub _ _ (narrow.start_seed i sign j) (BandRoom.belowSide_subset_domain _ hzDom)
    have hS : 0 ≤ ((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination sign j).scale j z).re) := by
      have hS1 : 1 ≤ ((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination sign j).scale j z).re) := narrow.scale_ge i sign j z hSmem
      linarith
    exact hB.trans (mul_le_mul_of_nonneg_right hKraw hS)
  · intro sign j h α hexc word hwQ z hzCol hzDom hread hd hwin
    have hlabQ := label hd
    have hB := hybridUniformSideGrowth plan D compat seeds Qeval inputs narrow i L hL Nf hNf0 hFiber QD hQDopen hQDsub hQDband hQDuses hLQ hLQt z (hQDom sign j z hzDom) sign j α word hlabQ hwQ (entering_belowSide _ h hzCol hzDom) (((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination sign j).scale j z).re)) rfl
      (fun e => (inputStart e).trans hread.1) hread.2
    have hSmem : z ∈ ((seeds.test i).geometry.room sign j).domain :=
      raiseStart_domain_sub _ _ (narrow.start_seed i sign j) hzDom
    have hS : 0 ≤ ((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination sign j).scale j z).re) := by
      have hS1 : 1 ≤ ((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination sign j).scale j z).re) := narrow.scale_ge i sign j z hSmem
      linarith
    exact hB.trans (mul_le_mul_of_nonneg_right hKraw hS)
  · intro sign j α l hlabR word hwQ z hzDom hreU hread hd
    obtain ⟨u0, hu0mem, hu0sign, hu0bg, hu0lab⟩ := hlabR
    have hlabIn : RequestedBackgroundLabel ((D.plan R).working) sign j α l :=
      ⟨u0, hUsesSub _ hu0mem, hu0sign, hu0bg, hu0lab⟩
    obtain ⟨hzQ, hzR⟩ := hBgDom sign j α l z (BandRoom.belowSide_subset_domain _ hzDom)
    have hB := hybridUniformBackgroundRawSide plan D compat seeds Qeval inputs narrow i sign j α l hlabIn word hwQ z hzQ hzR hzDom (((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination sign j).scale j z).re)) rfl
      (baseStart.trans hread.1) (liftDemand hd) hread.2
    have hSmem : z ∈ ((seeds.test i).geometry.room sign j).domain :=
      raiseStart_domain_sub _ _ (narrow.start_seed i sign j) (BandRoom.belowSide_subset_domain _ hzDom)
    have hS : 0 ≤ ((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination sign j).scale j z).re) := by
      have hS1 : 1 ≤ ((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination sign j).scale j z).re) := narrow.scale_ge i sign j z hSmem
      linarith
    exact hB.trans (mul_le_mul_of_nonneg_right hKbg hS)
  · intro sign j h α l hlabR hexc word hwQ z hzCol hzDom hread hd hwin
    obtain ⟨u0, hu0mem, hu0sign, hu0bg, hu0lab⟩ := hlabR
    have hlabIn : RequestedBackgroundLabel ((D.plan R).working) sign j α l :=
      ⟨u0, hUsesSub _ hu0mem, hu0sign, hu0bg, hu0lab⟩
    obtain ⟨hzQ, hzR⟩ := hBgDom sign j α l z hzDom
    have hB := hybridUniformBackgroundRawSide plan D compat seeds Qeval inputs narrow i sign j α l hlabIn word hwQ z hzQ hzR (entering_belowSide _ h hzCol hzDom) (((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination sign j).scale j z).re)) rfl
      (baseStart.trans hread.1) (liftDemand hd) hread.2
    have hSmem : z ∈ ((seeds.test i).geometry.room sign j).domain :=
      raiseStart_domain_sub _ _ (narrow.start_seed i sign j) hzDom
    have hS : 0 ≤ ((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination sign j).scale j z).re) := by
      have hS1 : 1 ≤ ((((narrowedTest plan D compat seeds Qeval inputs narrow i).geometry.determination sign j).scale j z).re) := narrow.scale_ge i sign j z hSmem
      linarith
    exact hB.trans (mul_le_mul_of_nonneg_right hKbg hS)


end Hilbert16.PacketCalculus
