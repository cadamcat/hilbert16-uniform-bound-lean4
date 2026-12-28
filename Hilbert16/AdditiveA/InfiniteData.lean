import Hilbert16.AdditiveA.InfiniteConstruction
import Hilbert16.AdditiveA.Pending.FormalJetRegularity
import Hilbert16.AdditiveA.Pending.InfiniteDriveBound
import Hilbert16.AdditiveA.Pending.InfiniteFields
import Hilbert16.AdditiveA.Pending.InfiniteResidualSplit
import Hilbert16.AdditiveA.Pending.InfiniteSoft
import Hilbert16.AdditiveA.Pending.InfiniteSubstitutionBound
import Hilbert16.AdditiveA.Pending.IntegrandRegularity
import Hilbert16.AdditiveA.Pending.OrderFacts
import Hilbert16.AdditiveA.Pending.TailIntegral
import Hilbert16.AdditivePrimitives.ImproperParametric
import Hilbert16.AdditivePrimitives.RadialBounds
import Hilbert16.AdditivePrimitives.RadialComparison
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.FormalRadialWordJet
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteRadialCoefficientJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteResidualOrder
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteWordDerivative
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.SelectedJetWord
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroPositiveArguments
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowPartial
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Integrability of the residual integrands at infinity

The residual of the differentiated triangular equation against a formal
truncation of admissible order `J` decays like `t^(β - J - 1)` up to
logarithms, where `β` is the word degree plus jet weight. The proof is an
induction on the length of the subword: the residual splits into the
substitution remainder of the nonprimitive jets, controlled by their Gevrey
remainders, and the previous infinite jets minus their formal truncations,
controlled by the previous step after integration from infinity.
Source: `06-additive.tex:978–994`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.AdditivePrimitives

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} {C : RadialSlowCoefficients A B D}

/-- Joint continuity and analyticity of the infinite jets of the word `[i,k)`. -/
def InfiniteRegular (T : InfiniteRadialCoefficientJets C) (i k : ℕ) : Prop :=
  ∀ word : List (Fin (S.count + 1 + p)), word.length ≤ D → ∀ q, C.threshold < q →
    ContinuousOn (fun x : ℝ × ComplexSpace (S.count + 1 + p) =>
      infiniteValue T i k word q x.1 x.2) (Ici q ×ˢ C.zeroProfileBox) ∧
    ∀ w, q ≤ w → AnalyticOnNhd ℂ (infiniteValue T i k word q w) C.zeroProfileBox

/-- The fixed-order envelope of the infinite jets of `[i,k)` against their
formal truncation of order `J`, below the coefficient cutoff. -/
def InfiniteEnvelope (T : InfiniteRadialCoefficientJets C) (i k J : ℕ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (word : List (Fin (S.count + 1 + p))) (q t : ℝ)
    (z : ComplexSpace (S.count + 1 + p)),
    word.length ≤ D → C.threshold < q → q ≤ t → (J : ℝ) ≤ T.cutoff * t →
    z ∈ C.zeroProfileBox →
    ‖infiniteValue T i k word q t z - formalRadialWordJet B i k J word q t z‖ ≤
      K * (t ^ ((slowWordDegree A.degree i k : ℝ) + (radialJetWeight S word : ℝ) - J) *
        logWeight q t ^ length)

theorem infinite_regular_self (T : InfiniteRadialCoefficientJets C) (k : ℕ) :
    InfiniteRegular T k k := by
  intro word _ q _
  refine ⟨?_, fun w _ => ?_⟩
  · have : (fun x : ℝ × ComplexSpace (S.count + 1 + p) => infiniteValue T k k word q x.1 x.2) =
        fun _ => if word = [] then 1 else 0 :=
      funext fun x => (infiniteValue_soft T).2.1 k word q x.1 x.2
    rw [this]; exact continuousOn_const
  · have : infiniteValue T k k word q w = fun _ => if word = [] then 1 else 0 :=
      funext fun z => (infiniteValue_soft T).2.1 k word q w z
    rw [this]; exact analyticOnNhd_const

theorem infinite_envelope_self (T : InfiniteRadialCoefficientJets C) {k : ℕ} (hk : k ≤ length)
    {J : ℕ} (hJ : 1 ≤ J) : InfiniteEnvelope T k k J := by
  refine ⟨0, le_rfl, fun word q t z _ _ _ _ _ => ?_⟩
  rw [(infiniteValue_soft T).2.1, (infiniteOrder_facts (B := B) (D := D)).2 k J word q t z hk hJ, sub_self,
    norm_zero, zero_mul]

/-- The integrability data of the residual integrand from the regularity
and the reference-order envelope of the previous subword. -/
theorem infinite_data_step (T : InfiniteRadialCoefficientJets C) (e : Fin length) {k : ℕ}
    (hek : e.val < k) (hk : k ≤ length) (hreg : InfiniteRegular T (e.val + 1) k)
    (henv : InfiniteEnvelope T (e.val + 1) k (infiniteOrder A D))
    {word : List (Fin (S.count + 1 + p))} (hword : word.length ≤ D) {q : ℝ}
    (hq : C.threshold < q) :
    ImproperData C.zeroProfileBox
      (fun t z => infiniteIntegrand T (infiniteValue T) e k word q t z) q := by
  obtain ⟨K₁, hK₁, hE⟩ := henv
  obtain ⟨K₂, hK₂, hS⟩ := infinite_substitution_bound T (infiniteOrder A D)
  have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
  have hc := T.cutoff_positive
  have hJc : comparisonOrder (A := A) (D := D) ≤ infiniteOrder A D := Nat.le_succ _
  have hal := order_large (A := A) (D := D) hJc e.val k hword
  set a : ℝ := (infiniteOrder A D : ℝ) -
    ((slowWordDegree A.degree e.val k : ℝ) + (radialJetWeight S word : ℝ)) with ha
  have hexp : -a - 1 = (slowWordDegree A.degree e.val k : ℝ) + (radialJetWeight S word : ℝ) -
      (infiniteOrder A D : ℝ) - 1 := by rw [ha]; ring
  have hreg' := infiniteIntegrand_regular T (infiniteValue T) e hek hk hword hq
    (fun word' hword' => hreg word' hword' q hq)
  obtain ⟨hint, -⟩ := tail_integral_facts.1 (S := length) hq0
    (le_max_left q ((infiniteOrder A D : ℝ) / T.cutoff)) hal
  refine tail_integral_facts.2 (isOpen_zeroProfileBox C) hreg'.1 (fun s hs => hreg'.2 s hs)
    (hint.const_mul (2 ^ D * T.constant * K₁ + K₂)) ?_
  intro s hs y hy
  have hqs : q ≤ s := (le_max_left _ _).trans hs.le
  have hJs : (infiniteOrder A D : ℝ) ≤ T.cutoff * s := by
    have h := lt_of_le_of_lt (le_max_right _ _) hs
    rw [div_lt_iff₀ hc] at h; linarith
  have hsplit := infinite_residual_split T (infiniteValue T) e hek hk (infiniteOrder A D) word
    hq hqs hy
  have h1 := infinite_drive_bound T (infiniteValue T) e hek (infiniteOrder A D) hword hq hqs hy
    hK₁ (fun word' hword' => hE word' q s y hword' hq hqs hJs hy)
  have h2 := hS e k word q s y hek hk hword hq hqs hJs hy
  show ‖infiniteIntegrand T (infiniteValue T) e k word q s y‖ ≤ _
  unfold infiniteIntegrand
  rw [hsplit, hexp]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by unfold logWeight; ring

/-- The envelope of order `J` from the integrability data of the residual
integrands and the envelope of the previous subword. -/
theorem infinite_envelope_step (T : InfiniteRadialCoefficientJets C) (e : Fin length) {k : ℕ}
    (hek : e.val < k) (hk : k ≤ length)
    (hdata : ∀ word : List (Fin (S.count + 1 + p)), word.length ≤ D → ∀ q, C.threshold < q →
      ImproperData C.zeroProfileBox
        (fun t z => infiniteIntegrand T (infiniteValue T) e k word q t z) q)
    {J : ℕ} (hJ : infiniteOrder A D ≤ J) (henv : InfiniteEnvelope T (e.val + 1) k J) :
    InfiniteEnvelope T e.val k J := by
  obtain ⟨K₁, hK₁, hE⟩ := henv
  obtain ⟨K₂, hK₂, hS⟩ := infinite_substitution_bound T J
  have hT := T.constant_positive
  refine ⟨(2 ^ D * T.constant * K₁ + K₂) * 2 ^ length, by positivity, ?_⟩
  intro word q t z hword hq hqt hJt hz
  have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
  have hc := T.cutoff_positive
  have hres := (infiniteOrder_facts (B := B)).1 J hJ
  have hfields := infinite_fields_of_data T e hek hk hword hq (hdata word hword q hq)
  obtain ⟨hnorm, -⟩ := hfields.2.2.2 z J hz hres
  obtain ⟨-, hrep⟩ := hnorm t hqt
  rw [hrep, norm_neg]
  have hal := order_large (A := A) (D := D) (le_trans (Nat.le_succ _) hJ) e.val k hword
  set a : ℝ := (J : ℝ) -
    ((slowWordDegree A.degree e.val k : ℝ) + (radialJetWeight S word : ℝ)) with ha
  have hexp : -a - 1 = (slowWordDegree A.degree e.val k : ℝ) + (radialJetWeight S word : ℝ) -
      (J : ℝ) - 1 := by rw [ha]; ring
  have hexp' : -a = (slowWordDegree A.degree e.val k : ℝ) + (radialJetWeight S word : ℝ) -
      (J : ℝ) := by rw [ha]; ring
  obtain ⟨hint, hle⟩ := tail_integral_facts.1 (S := length) hq0 hqt hal
  have hpt : ∀ s ∈ Ioi t,
      ‖infiniteWordDerivative A T.value (infiniteValue T) e k word q s z -
        deriv (fun s' => formalRadialWordJet B e.val k J word q s' z) s‖ ≤
      (2 ^ D * T.constant * K₁ + K₂) * (s ^ (-a - 1) * (1 + Real.log (s / q)) ^ length) := by
    intro s hs
    have hts : t < s := hs
    have hqs : q ≤ s := hqt.trans hts.le
    have hJs : (J : ℝ) ≤ T.cutoff * s := hJt.trans (mul_le_mul_of_nonneg_left hts.le hc.le)
    have hderiv : deriv (fun s' => formalRadialWordJet B e.val k J word q s' z) s =
        formalJetDerivative B e k J word q s z :=
      (((formal_jet_regularity C hek.le hk J word hq).2.2 e rfl hek).2.2 s z
        (lt_of_le_of_lt hqt hts) hz).deriv
    rw [hderiv, infinite_residual_split T (infiniteValue T) e hek hk J word hq hqs hz, hexp]
    have h1 := infinite_drive_bound T (infiniteValue T) e hek J hword hq hqs hz hK₁
      (fun word' hword' => hE word' q s z hword' hq hqs hJs hz)
    have h2 := hS e k word q s z hek hk hword hq hqs hJs hz
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by unfold logWeight; ring
  have hK0 : 0 ≤ 2 ^ D * T.constant * K₁ + K₂ := by positivity
  calc _ ≤ ∫ s in Ioi t, (2 ^ D * T.constant * K₁ + K₂) *
        (s ^ (-a - 1) * (1 + Real.log (s / q)) ^ length) :=
        norm_integral_le_of_norm_le (hint.const_mul _)
          (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
    _ = (2 ^ D * T.constant * K₁ + K₂) *
        ∫ s in Ioi t, s ^ (-a - 1) * (1 + Real.log (s / q)) ^ length := integral_const_mul _ _
    _ ≤ (2 ^ D * T.constant * K₁ + K₂) *
        (2 ^ length * (t ^ (-a) * (1 + Real.log (t / q)) ^ length)) :=
        mul_le_mul_of_nonneg_left hle hK0
    _ = _ := by rw [hexp']; unfold logWeight; ring

/-- Regularity and all fixed-order envelopes, by induction on the length of
the subword ending at `k`. -/
theorem infinite_regular_envelope (T : InfiniteRadialCoefficientJets C) {k : ℕ}
    (hk : k ≤ length) : ∀ d, d ≤ k → InfiniteRegular T (k - d) k ∧
      ∀ J, infiniteOrder A D ≤ J → InfiniteEnvelope T (k - d) k J
  | 0, _ => by
    simp only [Nat.sub_zero]
    exact ⟨infinite_regular_self T k, fun J hJ =>
      infinite_envelope_self T hk (le_trans (Nat.le_add_left 1 _) hJ)⟩
  | d + 1, hd => by
    obtain ⟨hreg, henv⟩ := infinite_regular_envelope T hk d (by omega)
    have he : k - (d + 1) < length := by omega
    have hek : (⟨k - (d + 1), he⟩ : Fin length).val < k := by simp only; omega
    have he1 : (⟨k - (d + 1), he⟩ : Fin length).val + 1 = k - d := by simp only; omega
    rw [← he1] at hreg henv
    have hdata := fun word hword q hq =>
      infinite_data_step T ⟨k - (d + 1), he⟩ hek hk hreg (henv _ le_rfl) (word := word) hword
        (q := q) hq
    refine ⟨fun word hword q hq => ?_, fun J hJ =>
      infinite_envelope_step T ⟨k - (d + 1), he⟩ hek hk hdata hJ (henv J hJ)⟩
    have hf := infinite_fields_of_data T ⟨k - (d + 1), he⟩ hek hk hword hq (hdata word hword q hq)
    exact ⟨hf.1, hf.2.1⟩

/-- The residual integrands have the parametric integrability data on the
half-line. Source: `06-additive.tex:978–994`. -/
theorem infinite_integrand_data (T : InfiniteRadialCoefficientJets C) (e : Fin length)
    {k : ℕ} (hek : e.val < k) (hk : k ≤ length) {word : List (Fin (S.count + 1 + p))}
    (hword : word.length ≤ D) {q : ℝ} (hq : C.threshold < q) :
    ImproperData C.zeroProfileBox
      (fun t z => infiniteIntegrand T (infiniteValue T) e k word q t z) q := by
  obtain ⟨hreg, henv⟩ := infinite_regular_envelope T hk (k - (e.val + 1)) (by omega)
  have he1 : k - (k - (e.val + 1)) = e.val + 1 := by omega
  rw [he1] at hreg henv
  exact infinite_data_step T e hek hk hreg (henv _ le_rfl) hword hq

/-- Every fixed-order envelope beyond the reference order.
Source: `06-additive.tex:978–994`. -/
theorem infinite_envelope (T : InfiniteRadialCoefficientJets C) {i k : ℕ} (hik : i ≤ k)
    (hk : k ≤ length) {J : ℕ} (hJ : infiniteOrder A D ≤ J) : InfiniteEnvelope T i k J := by
  have h := (infinite_regular_envelope T hk (k - i) (by omega)).2 J hJ
  rwa [show k - (k - i) = i by omega] at h

/-- Regularity of all infinite jets. -/
theorem infinite_regular (T : InfiniteRadialCoefficientJets C) {i k : ℕ} (hik : i ≤ k)
    (hk : k ≤ length) : InfiniteRegular T i k := by
  have h := (infinite_regular_envelope T hk (k - i) (by omega)).1
  rwa [show k - (k - i) = i by omega] at h

end Hilbert16.AdditiveA
