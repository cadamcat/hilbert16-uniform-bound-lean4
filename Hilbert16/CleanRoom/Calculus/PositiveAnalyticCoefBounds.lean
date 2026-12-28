import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteProductJetBounds
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawTaylorRepresentatives
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticDefects
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwning
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSources
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.Retest.PrefixSupport
/-! # Bounds of the coefficients of the defects of the analytic output

A coefficient of the defect of an output raw is a jet of a derivative of the operation at the
zero-prefix tuple times a product of the members' letters. With the derivatives of the operation
of jets at most `K` and the letters of jets at most `M ≥ 1`, its size is at most
`2^r K (2^r M)^K₀`, `K₀` the length of the longest completed word. Its logarithmic size is then a
constant plus `K₀ log M`. If the letters lose at most `ε` times the cost of a source plus a
constant, and `K₀ ε` is at most the fraction `1 - lam` of the source's precision, the
coefficient is absorbed by that source with a fixed constant.
Source: `04-calculus.tex:407–452,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.AnalyticOperations.ArgumentTaylor
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

section Representatives

variable {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}

/-- The jets of the coefficient of a zero-prefix defect. -/
theorem defectCoefZero_jet_le (R : CompletedRawTaylorRepresentative A sign d μ)
    {U : Set (ComplexSpace s)} {f : ComplexSpace s → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain U) {r : ℕ} {K M : ℝ} (hK : 0 ≤ K)
    (hM : 1 ≤ M) (p : CompletedPrefixTaylorIndex A sign d μ) (i : Fin s)
    (hcoeff : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r →
      ‖complexIndependentJet w (fun x => (1 / (p.1.val.length.factorial : ℂ)) *
        analyticCoordinateJet [i] (analyticCoordinateJet (List.ofFn p.2.val) f)
          (R.base.tuple x)) x‖ ≤ K)
    (hfac : ∀ (q : Fin p.1.val.length) (w : List (ComplexDerivativeSlot (n + k))),
      w.length ≤ r → ‖complexIndependentJet w (factorValue R p q) x‖ ≤ M)
    (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ r) :
    ‖complexIndependentJet w (defectCoefZero R f p i) x‖ ≤
      (2 : ℝ) ^ r * K * ((2 : ℝ) ^ r * M) ^ maxWordLength A sign d μ := by
  have hV := R.domain_open U
  have h2M : 1 ≤ (2 : ℝ) ^ r * M :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hM
  have hcs : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (1 / (p.1.val.length.factorial : ℂ)) *
      analyticCoordinateJet [i] (analyticCoordinateJet (List.ofFn p.2.val) f)
        (R.base.tuple x)) (R.domain U) :=
    contDiffOn_const.mul (coordinateJet_smooth (analyticCoordinateJet_on (List.ofFn p.2.val) hf)
      [i] (completed_tuple_smooth R U) (completed_tuple_mapsTo R U))
  have hps : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∏ q ∈ Finset.univ, factorValue R p q x)
      (R.domain U) :=
    contDiffOn_prod fun q _ => completed_factor_smooth R U p q
  have hprod := norm_independentJet_finprod_uniform Finset.univ
    (fun q x' => factorValue R p q x') hV (fun q _ => completed_factor_smooth R U p q) hM hx
    (fun q _ => hfac q)
  have h1 := norm_independentJet_mul_uniform hV hcs hps hK
    (pow_nonneg (zero_le_one.trans h2M) _) hx hcoeff hprod w hw
  rw [Finset.card_univ, Fintype.card_fin] at h1
  refine h1.trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2M (length_le_maxWordLength p))
    (mul_nonneg (by positivity) hK)

/-- The jets of the coefficient of a letter defect. -/
theorem defectCoefFactor_jet_le (R : CompletedRawTaylorRepresentative A sign d μ)
    {U : Set (ComplexSpace s)} {f : ComplexSpace s → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain U) {r : ℕ} {K M : ℝ} (hK : 0 ≤ K)
    (hM : 1 ≤ M) (p : CompletedPrefixTaylorIndex A sign d μ) (q : Fin p.1.val.length)
    (hcoeff : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r →
      ‖complexIndependentJet w (fun x => (1 / (p.1.val.length.factorial : ℂ)) *
        analyticCoordinateJet (List.ofFn p.2.val) f (R.base.tuple x)) x‖ ≤ K)
    (hfac : ∀ (q' : Fin p.1.val.length) (w : List (ComplexDerivativeSlot (n + k))),
      w.length ≤ r → ‖complexIndependentJet w (factorValue R p q') x‖ ≤ M)
    (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ r) :
    ‖complexIndependentJet w (defectCoefFactor R f p q) x‖ ≤
      (2 : ℝ) ^ r * K * ((2 : ℝ) ^ r * M) ^ maxWordLength A sign d μ := by
  have hV := R.domain_open U
  have h2M : 1 ≤ (2 : ℝ) ^ r * M :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hM
  have hcs : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (1 / (p.1.val.length.factorial : ℂ)) *
      analyticCoordinateJet (List.ofFn p.2.val) f (R.base.tuple x)) (R.domain U) :=
    contDiffOn_const.mul (coordinateJet_smooth hf (List.ofFn p.2.val)
      (completed_tuple_smooth R U) (completed_tuple_mapsTo R U))
  have hps : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∏ q' ∈ Finset.univ.erase q, factorValue R p q' x)
      (R.domain U) :=
    contDiffOn_prod fun q' _ => completed_factor_smooth R U p q'
  have hprod := norm_independentJet_finprod_uniform (Finset.univ.erase q)
    (fun q' x' => factorValue R p q' x') hV (fun q' _ => completed_factor_smooth R U p q') hM hx
    (fun q' _ => hfac q')
  have h1 := norm_independentJet_mul_uniform hV hcs hps hK
    (pow_nonneg (zero_le_one.trans h2M) _) hx hcoeff hprod w hw
  refine h1.trans ?_
  have hcard : (Finset.univ.erase q).card ≤ maxWordLength A sign d μ :=
    (Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans (length_le_maxWordLength p))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2M hcard)
    (mul_nonneg (by positivity) hK)

end Representatives

/-! ## Numerics -/

theorem logPlusNorm_zero' : logPlusNorm (0 : ℂ) = 0 := by
  unfold logPlusNorm
  simp

theorem logPlusNorm_le_of_jet_bound {z : ℂ} {r K₀ : ℕ} {K M : ℝ} (hM : 1 ≤ M)
    (h : ‖z‖ ≤ (2 : ℝ) ^ r * K * ((2 : ℝ) ^ r * M) ^ K₀) :
    logPlusNorm z ≤
      Real.log (max 1 ((2 : ℝ) ^ r * K * ((2 : ℝ) ^ r) ^ K₀)) + K₀ * Real.log M := by
  have h' : ‖z‖ ≤ ((2 : ℝ) ^ r * K * ((2 : ℝ) ^ r) ^ K₀) * M ^ K₀ := by
    refine h.trans (le_of_eq ?_)
    rw [mul_pow]
    ring
  exact (logPlusNorm_le_of_norm_le h').trans (log_max_one_mul_pow_le hM K₀)

theorem absorb_numerics {X A₀ ε U K' P lam : ℝ} {K₀ : ℕ} (hU : 0 ≤ U)
    (habs : (K₀ : ℝ) * ε ≤ (1 - lam) * P) (hX : X ≤ A₀ + K₀ * (ε * U + K')) :
    X ≤ (1 - lam) * P * U + (A₀ + K₀ * K') := by
  have h1 : (K₀ : ℝ) * ε * U ≤ (1 - lam) * P * U := mul_le_mul_of_nonneg_right habs hU
  have h2 : A₀ + K₀ * (ε * U + K') = (K₀ : ℝ) * ε * U + (A₀ + K₀ * K') := by ring
  rw [h2] at hX
  exact hX.trans (add_le_add_left h1 _)

theorem absorb_nonneg {ε U K' P lam : ℝ} {K₀ : ℕ} {A₀ : ℝ} (hA₀ : 0 ≤ A₀) (hε : 0 ≤ ε)
    (hK' : 0 ≤ K') (hU : 0 ≤ U) (habs : (K₀ : ℝ) * ε ≤ (1 - lam) * P) :
    0 ≤ (1 - lam) * P * U + (A₀ + K₀ * K') := by
  have h0 : 0 ≤ (K₀ : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have h1 : 0 ≤ (1 - lam) * P := h0.trans habs
  have h2 : 0 ≤ (K₀ : ℝ) * K' := mul_nonneg (Nat.cast_nonneg _) hK'
  have h3 : 0 ≤ (1 - lam) * P * U := mul_nonneg h1 hU
  linarith

/-! ## The coefficients of an output raw -/

section Output

variable (H : RegularOperation A B) (rm : Room A H.domain) {Rq : PacketRequest m n k b}
  {T : PacketTest F n b Rq}

/-- The derivatives of the operation, with and without one more coordinate, along every smooth
tuple with the members' zero-prefix jets at the point, have jets at most `K` up to order `r`. -/
def CoeffJetBound (members : ∀ i, PacketEvaluation (A.core i) T) (sign : Bool)
    (d : Fin (m + 1)) (α : Space d.val) (z : ℂ) (r : ℕ) (K : ℝ) : Prop :=
  ∀ (y : ComplexSpace (n + k) → ComplexSpace s) (V : Set (ComplexSpace (n + k))), IsOpen V →
    T.input z ∈ V → (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y x i) V) → MapsTo y V H.domain →
    (∀ i w, complexIndependentJet w (fun x => y x i) (T.input z) =
      ((members i).raw sign ⟨d, 0⟩).jet w z) →
    ∀ (p : CompletedPrefixTaylorIndex A sign d α) (v : List (ComplexDerivativeSlot (n + k))),
      v.length ≤ r →
      ‖complexIndependentJet v (fun x => (1 / (p.1.val.length.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn p.2.val) H.value (y x)) (T.input z)‖ ≤ K ∧
      ∀ i, ‖complexIndependentJet v (fun x => (1 / (p.1.val.length.factorial : ℂ)) *
          analyticCoordinateJet [i] (analyticCoordinateJet (List.ofFn p.2.val) H.value) (y x))
          (T.input z)‖ ≤ K

variable (Eout : PacketEvaluation (core H rm) T) (members : ∀ i, PacketEvaluation (A.core i) T)
  (sign : Bool) (d : Fin (m + 1)) (α : Space d.val)
  (hL : ∀ i (ν : Space d.val), ((members i).raw sign ⟨d, ν⟩).lift = (Eout.raw sign ⟨d, α⟩).lift)
  (w : List (ComplexDerivativeSlot (n + k)))

theorem splitWord_length_le (t : Fin (wordSplits w).length) :
    ((wordSplits w)[t.1]'t.2).1.length ≤ w.length := by
  have hmem : (wordSplits w)[t.1]'t.2 ∈ wordSplits w := by simp
  have h := wordSplits_length w _ hmem
  omega

/-- **The size of a zero-prefix coefficient of an output raw.** -/
theorem outputCoefZero_norm_le {z : ℂ} (h : DefectPoint H rm Eout members sign d α z)
    {r : ℕ} {K M : ℝ} (hK : 0 ≤ K) (hM : 1 ≤ M) (hw : w.length ≤ r)
    (hcoeff : CoeffJetBound H members sign d α z r K)
    (hb : ∀ i, ∀ ν ∈ wordLetters A sign d α i, ∀ v : List (ComplexDerivativeSlot (n + k)),
      v.length ≤ r → ‖((members i).raw sign ⟨d, exponentCoordinates d.val ν⟩).jet v z‖ ≤ M)
    (p : CompletedPrefixTaylorIndex A sign d α) (i : Fin s) (t : Fin (wordSplits w).length) :
    ‖outputCoefZero H rm Eout members sign d α hL w p i t z‖ ≤
      (2 : ℝ) ^ r * K * ((2 : ℝ) ^ r * M) ^ maxWordLength A sign d α := by
  rw [outputCoefZero_eq H rm Eout members sign d α hL w h]
  have hx := defectRep_mem H rm Eout members sign d α hL h
  have hc := hcoeff _ _ ((defectRep H rm Eout members sign d α hL h).domain_open H.domain) hx
    (completed_tuple_smooth _ H.domain) (completed_tuple_mapsTo _ H.domain)
    (defectRep_tuple H rm Eout members sign d α hL h) p
  exact defectCoefZero_jet_le _ H.analytic hx hK hM p i (fun v hv => (hc v hv).2 i)
    (fun q v hv => by
      rw [defectRep_factor H rm Eout members sign d α hL h p q v]
      exact hb _ _ (get_mem_wordLetters p q) v hv)
    _ ((splitWord_length_le w t).trans hw)

/-- **The size of a letter coefficient of an output raw.** -/
theorem outputCoefFactor_norm_le {z : ℂ} (h : DefectPoint H rm Eout members sign d α z)
    {r : ℕ} {K M : ℝ} (hK : 0 ≤ K) (hM : 1 ≤ M) (hw : w.length ≤ r)
    (hcoeff : CoeffJetBound H members sign d α z r K)
    (hb : ∀ i, ∀ ν ∈ wordLetters A sign d α i, ∀ v : List (ComplexDerivativeSlot (n + k)),
      v.length ≤ r → ‖((members i).raw sign ⟨d, exponentCoordinates d.val ν⟩).jet v z‖ ≤ M)
    (p : CompletedPrefixTaylorIndex A sign d α) (q : Fin p.1.val.length)
    (t : Fin (wordSplits w).length) :
    ‖outputCoefFactor H rm Eout members sign d α hL w p q t z‖ ≤
      (2 : ℝ) ^ r * K * ((2 : ℝ) ^ r * M) ^ maxWordLength A sign d α := by
  rw [outputCoefFactor_eq H rm Eout members sign d α hL w h]
  have hx := defectRep_mem H rm Eout members sign d α hL h
  have hc := hcoeff _ _ ((defectRep H rm Eout members sign d α hL h).domain_open H.domain) hx
    (completed_tuple_smooth _ H.domain) (completed_tuple_mapsTo _ H.domain)
    (defectRep_tuple H rm Eout members sign d α hL h) p
  exact defectCoefFactor_jet_le _ H.analytic hx hK hM p q (fun v hv => (hc v hv).1)
    (fun q' v hv => by
      rw [defectRep_factor H rm Eout members sign d α hL h p q' v]
      exact hb _ _ (get_mem_wordLetters p q') v hv)
    _ ((splitWord_length_le w t).trans hw)

/-- **Absorption of a zero-prefix coefficient.** Where the defect identity holds, let the
derivatives of the operation have jets at most `K` and the members' letters lose at most
`ε U + K'`. If `K₀ ε ≤ (1 - lam) P`, the coefficient's logarithmic size is at most
`(1 - lam) P U` plus a constant that depends only on `r`, `K`, `K₀` and `K'`. -/
theorem outputCoefZero_absorb {z : ℂ} {r : ℕ} {K ε U K' P lam : ℝ} (hK : 0 ≤ K)
    (hε : 0 ≤ ε) (hK' : 0 ≤ K') (hU : 0 ≤ U) (hw : w.length ≤ r)
    (habs : (maxWordLength A sign d α : ℝ) * ε ≤ (1 - lam) * P)
    (hcoeff : DefectPoint H rm Eout members sign d α z → CoeffJetBound H members sign d α z r K)
    (hb : DefectPoint H rm Eout members sign d α z →
      ∀ i, ∀ ν ∈ wordLetters A sign d α i, ∀ v : List (ComplexDerivativeSlot (n + k)),
        v.length ≤ r →
        logPlusNorm (((members i).raw sign ⟨d, exponentCoordinates d.val ν⟩).jet v z) ≤
          ε * U + K')
    (p : CompletedPrefixTaylorIndex A sign d α) (i : Fin s) (t : Fin (wordSplits w).length) :
    logPlusNorm (outputCoefZero H rm Eout members sign d α hL w p i t z) ≤
      (1 - lam) * P * U + (Real.log (max 1 ((2 : ℝ) ^ r * K *
        ((2 : ℝ) ^ r) ^ maxWordLength A sign d α)) + maxWordLength A sign d α * K') := by
  have hA₀ : 0 ≤ Real.log (max 1 ((2 : ℝ) ^ r * K *
      ((2 : ℝ) ^ r) ^ maxWordLength A sign d α)) := Real.log_nonneg (le_max_left _ _)
  by_cases h : DefectPoint H rm Eout members sign d α z
  · have hM : 1 ≤ Real.exp (ε * U + K') :=
      Real.one_le_exp (add_nonneg (mul_nonneg hε hU) hK')
    have hn := outputCoefZero_norm_le H rm Eout members sign d α hL w h hK hM hw (hcoeff h)
      (fun i ν hν v hv => (norm_le_exp_logPlusNorm _).trans
        (Real.exp_le_exp.mpr (hb h i ν hν v hv))) p i t
    have hl := logPlusNorm_le_of_jet_bound hM hn
    rw [Real.log_exp] at hl
    exact absorb_numerics hU habs hl
  · rw [outputCoefZero_of_not H rm Eout members sign d α hL w h, logPlusNorm_zero']
    exact absorb_nonneg hA₀ hε hK' hU habs

/-- **Absorption of a letter coefficient.** -/
theorem outputCoefFactor_absorb {z : ℂ} {r : ℕ} {K ε U K' P lam : ℝ} (hK : 0 ≤ K)
    (hε : 0 ≤ ε) (hK' : 0 ≤ K') (hU : 0 ≤ U) (hw : w.length ≤ r)
    (habs : (maxWordLength A sign d α : ℝ) * ε ≤ (1 - lam) * P)
    (hcoeff : DefectPoint H rm Eout members sign d α z → CoeffJetBound H members sign d α z r K)
    (hb : DefectPoint H rm Eout members sign d α z →
      ∀ i, ∀ ν ∈ wordLetters A sign d α i, ∀ v : List (ComplexDerivativeSlot (n + k)),
        v.length ≤ r →
        logPlusNorm (((members i).raw sign ⟨d, exponentCoordinates d.val ν⟩).jet v z) ≤
          ε * U + K')
    (p : CompletedPrefixTaylorIndex A sign d α) (q : Fin p.1.val.length)
    (t : Fin (wordSplits w).length) :
    logPlusNorm (outputCoefFactor H rm Eout members sign d α hL w p q t z) ≤
      (1 - lam) * P * U + (Real.log (max 1 ((2 : ℝ) ^ r * K *
        ((2 : ℝ) ^ r) ^ maxWordLength A sign d α)) + maxWordLength A sign d α * K') := by
  have hA₀ : 0 ≤ Real.log (max 1 ((2 : ℝ) ^ r * K *
      ((2 : ℝ) ^ r) ^ maxWordLength A sign d α)) := Real.log_nonneg (le_max_left _ _)
  by_cases h : DefectPoint H rm Eout members sign d α z
  · have hM : 1 ≤ Real.exp (ε * U + K') :=
      Real.one_le_exp (add_nonneg (mul_nonneg hε hU) hK')
    have hn := outputCoefFactor_norm_le H rm Eout members sign d α hL w h hK hM hw (hcoeff h)
      (fun i ν hν v hv => (norm_le_exp_logPlusNorm _).trans
        (Real.exp_le_exp.mpr (hb h i ν hν v hv))) p q t
    have hl := logPlusNorm_le_of_jet_bound hM hn
    rw [Real.log_exp] at hl
    exact absorb_numerics hU habs hl
  · rw [outputCoefFactor_of_not H rm Eout members sign d α hL w h, logPlusNorm_zero']
    exact absorb_nonneg hA₀ hε hK' hU habs

end Output

#print axioms defectCoefZero_jet_le
#print axioms defectCoefFactor_jet_le
#print axioms outputCoefZero_absorb
#print axioms outputCoefFactor_absorb

end Hilbert16.CleanRoom.PositiveAnalytic
