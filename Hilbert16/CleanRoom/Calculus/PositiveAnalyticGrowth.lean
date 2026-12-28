import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteProductJetBounds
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
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticJetBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwning
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningAt
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningFamily
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRecenterBounds
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.Retest.PrefixSupport
/-! # Growth of the raw labels of the analytic output

A raw of the output is a finite sum, over the completed colored words of its prefix, of a
derivative of the operation at the members' zero-prefix tuple times a product of the members'
raws at the letters of the word. On a ball inside the operation's domain the derivatives have
bounded jets, so the jets of the output's raw grow at most like the power, of the length of the
longest completed word, of the jets of the members' letters. Its logarithmic growth is therefore
a fixed multiple of the members' growth, once the scale exceeds one numerical threshold.
Source: `04-calculus.tex:288–306,623–640`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Metric Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations Hilbert16.AnalyticOperations.ArgumentTaylor
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

section Representatives

variable {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}

theorem completed_tuple_smooth (R : CompletedRawTaylorRepresentative A sign d μ)
    (U : Set (ComplexSpace s)) (i : Fin s) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => R.base.tuple x i) (R.domain U) :=
  (((A.core i).raw sign ⟨d, 0⟩).smooth (R.base.input i)).mono fun x hx =>
    mem_iInter.mp (interior_subset ((R.mem_domain U x).mp hx).1).1 i

theorem completed_tuple_mapsTo (R : CompletedRawTaylorRepresentative A sign d μ)
    (U : Set (ComplexSpace s)) : MapsTo R.base.tuple (R.domain U) U := fun x hx =>
  (interior_subset ((R.mem_domain U x).mp hx).1).2

theorem completed_factor_smooth (R : CompletedRawTaylorRepresentative A sign d μ)
    (U : Set (ComplexSpace s)) (p : CompletedPrefixTaylorIndex A sign d μ)
    (q : Fin p.1.val.length) :
    ContDiffOn ℝ (⊤ : ℕ∞) (((A.core (p.2.val q)).raw sign
      ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).value (R.factor p q)) (R.domain U) :=
  (((A.core (p.2.val q)).raw sign _).smooth _).mono fun x hx => ((R.mem_domain U x).mp hx).2 p q

/-- **Jets of a completed raw value.** If the derivatives of the operation at the zero-prefix
tuple have jets at most `K` and the members' letters have jets at most `M ≥ 1`, the jets of the
completed raw value are at most the number of completed words times
`2^r K (2^r M)^K₀`, where `K₀` is the length of the longest completed word. -/
theorem completed_value_jet_le (R : CompletedRawTaylorRepresentative A sign d μ)
    {U : Set (ComplexSpace s)} {f : ComplexSpace s → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain U) {r : ℕ} {K M : ℝ} (hK : 0 ≤ K)
    (hM : 1 ≤ M)
    (hcoeff : ∀ (p : CompletedPrefixTaylorIndex A sign d μ)
      (w : List (ComplexDerivativeSlot (n + k))), w.length ≤ r →
        ‖complexIndependentJet w (fun x => (1 / (p.1.val.length.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn p.2.val) f (R.base.tuple x)) x‖ ≤ K)
    (hfac : ∀ (p : CompletedPrefixTaylorIndex A sign d μ) (q : Fin p.1.val.length)
      (w : List (ComplexDerivativeSlot (n + k))), w.length ≤ r →
        ‖complexIndependentJet w (((A.core (p.2.val q)).raw sign
          ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).value (R.factor p q)) x‖ ≤ M)
    (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ r) :
    ‖complexIndependentJet w (R.value f) x‖ ≤
      (Fintype.card (CompletedPrefixTaylorIndex A sign d μ) : ℝ) *
        ((2 : ℝ) ^ r * K * ((2 : ℝ) ^ r * M) ^ maxWordLength A sign d μ) := by
  classical
  have hV := R.domain_open U
  have hcs : ∀ p : CompletedPrefixTaylorIndex A sign d μ, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (1 / (p.1.val.length.factorial : ℂ)) *
        analyticCoordinateJet (List.ofFn p.2.val) f (R.base.tuple x)) (R.domain U) := fun p =>
    coefficient_smooth hf _ p.2.val (completed_tuple_smooth R U) (completed_tuple_mapsTo R U)
  have hps : ∀ p : CompletedPrefixTaylorIndex A sign d μ, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => ∏ q : Fin p.1.val.length, ((A.core (p.2.val q)).raw sign
        ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).value (R.factor p q) x) (R.domain U) :=
    fun p => contDiffOn_prod fun q _ => completed_factor_smooth R U p q
  have hval : R.value f = fun x' => ∑ p ∈ (Finset.univ : Finset (CompletedPrefixTaylorIndex A sign d μ)),
      (1 / (p.1.val.length.factorial : ℂ)) *
        analyticCoordinateJet (List.ofFn p.2.val) f (R.base.tuple x') *
        ∏ q : Fin p.1.val.length, ((A.core (p.2.val q)).raw sign
          ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).value (R.factor p q) x' := rfl
  rw [hval, jet_sum hV _ _ (fun p _ => (hcs p).mul (hps p)) w hx]
  refine (norm_sum_le _ _).trans ?_
  have h2M : 1 ≤ (2 : ℝ) ^ r * M :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hM
  have hbound : ∀ p ∈ (Finset.univ : Finset (CompletedPrefixTaylorIndex A sign d μ)),
      ‖complexIndependentJet w (fun x' => (1 / (p.1.val.length.factorial : ℂ)) *
        analyticCoordinateJet (List.ofFn p.2.val) f (R.base.tuple x') *
        ∏ q : Fin p.1.val.length, ((A.core (p.2.val q)).raw sign
          ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).value (R.factor p q) x') x‖ ≤
        (2 : ℝ) ^ r * K * ((2 : ℝ) ^ r * M) ^ maxWordLength A sign d μ := by
    intro p _
    have hprod := norm_independentJet_finprod_uniform Finset.univ
      (fun q x' => ((A.core (p.2.val q)).raw sign
        ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).value (R.factor p q) x') hV
      (fun q _ => completed_factor_smooth R U p q) hM hx (fun q _ => hfac p q)
    have h1 := norm_independentJet_mul_uniform hV (hcs p) (hps p) hK
      (pow_nonneg (zero_le_one.trans h2M) _) hx (hcoeff p) hprod w hw
    rw [Finset.card_univ, Fintype.card_fin] at h1
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2M (length_le_maxWordLength p))
      (mul_nonneg (by positivity) hK)
  refine (Finset.sum_le_sum hbound).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Representatives

variable {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}

/-- **The jets of an output raw at one point.** At a point where the members cover their zero
prefix and the letters of the completed words of a label, at the determination of the output's
raw, and where the zero-prefix tuple lies in the operation's domain, the jets of the output's
raw are bounded by the coefficient bound `K` and the letter bound `M`. -/
theorem raw_jet_le_at (H : RegularOperation A B) (rm : Room A H.domain)
    (Eout : PacketEvaluation (core H rm) T) (Emem : ∀ i, PacketEvaluation (A.core i) T)
    (sign : Bool) (d : Fin (m + 1)) (α : Space d.val) {z : ℂ}
    (hzP : z ∈ Eout.domain sign ⟨d, α⟩)
    (hL : ∀ i (ν : Space d.val), ((Emem i).raw sign ⟨d, ν⟩).lift = (Eout.raw sign ⟨d, α⟩).lift)
    (hz0 : ∀ i, z ∈ (Emem i).domain sign ⟨d, 0⟩)
    (hzb : ∀ i, ∀ ν ∈ wordLetters A sign d α i,
      z ∈ (Emem i).domain sign ⟨d, exponentCoordinates d.val ν⟩)
    (hU0 : (fun i => ((Emem i).raw sign ⟨d, 0⟩).jet [] z) ∈ H.domain)
    {r : ℕ} {K M : ℝ} (hK : 0 ≤ K) (hM : 1 ≤ M)
    (hcoeff : ∀ (y : ComplexSpace (n + k) → ComplexSpace s) (V : Set (ComplexSpace (n + k))),
      IsOpen V → T.input z ∈ V → (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y x i) V) →
      MapsTo y V H.domain →
      (∀ i w, complexIndependentJet w (fun x => y x i) (T.input z) =
        ((Emem i).raw sign ⟨d, 0⟩).jet w z) →
      ∀ p ≤ maxWordLength A sign d α, ∀ col : Fin p → Fin s,
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r →
        ‖complexIndependentJet w (fun x => (1 / (p.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn col) H.value (y x)) (T.input z)‖ ≤ K)
    (hb : ∀ i, ∀ ν ∈ wordLetters A sign d α i, ∀ w : List (ComplexDerivativeSlot (n + k)),
      w.length ≤ r → ‖((Emem i).raw sign ⟨d, exponentCoordinates d.val ν⟩).jet w z‖ ≤ M)
    (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ r) :
    ‖(Eout.raw sign ⟨d, α⟩).jet w z‖ ≤
      (Fintype.card (CompletedPrefixTaylorIndex A sign d α) : ℝ) *
        ((2 : ℝ) ^ r * K * ((2 : ℝ) ^ r * M) ^ maxWordLength A sign d α) := by
  classical
  let x := T.input z
  let u0Sample (i : Fin s) := ((Emem i).raw sign ⟨d, 0⟩).sample_representative (hz0 i)
  let u0Rep (i : Fin s) := (u0Sample i).choose
  have u0Spec : ∀ i w, ((Emem i).raw sign ⟨d, 0⟩).jet w z = complexIndependentJet w
      (((A.core i).raw sign ⟨d, 0⟩).value (u0Rep i).representative) x :=
    fun i => (u0Sample i).choose_spec
  let bSample (i : Fin s) (ν : Retest.FlagExponent d.val) (hν : ν ∈ wordLetters A sign d α i) :=
    ((Emem i).raw sign ⟨d, exponentCoordinates d.val ν⟩).sample_representative (hzb i ν hν)
  have bSpec : ∀ i ν hν w, ((Emem i).raw sign ⟨d, exponentCoordinates d.val ν⟩).jet w z =
      complexIndependentJet w (((A.core i).raw sign ⟨d, exponentCoordinates d.val ν⟩).value
        (bSample i ν hν).choose.representative) x := fun i ν hν => (bSample i ν hν).choose_spec
  have harg : (fun i => (relift (u0Rep i) (hL i 0)).value) ∈ H.domain := by
    have h : (fun i => (relift (u0Rep i) (hL i 0)).value) =
        fun i => ((Emem i).raw sign ⟨d, 0⟩).jet [] z := funext fun i => (u0Spec i []).symm
    rw [h]
    exact hU0
  let PRep : RepresentativeAt ((core H rm).raw sign ⟨d, α⟩) (Eout.raw sign ⟨d, α⟩).lift x :=
    Hilbert16.AnalyticOperations.OrdinaryData.completedRawTaylorSourceAt H sign d α _ x (fun i => relift (u0Rep i) (hL i 0))
      (fun p q => relift (bSample (p.2.val q) (p.1.val.get q) (get_mem_wordLetters p q)).choose
        (hL _ _)) harg
  rw [evaluation_jet_at_representative (Eout.raw sign ⟨d, α⟩) hzP PRep w]
  exact completed_value_jet_le PRep.representative H.analytic PRep.contains hK hM
    (fun p w' hw' => hcoeff PRep.representative.base.tuple (PRep.representative.domain H.domain)
      (PRep.representative.domain_open _) PRep.contains
      (completed_tuple_smooth PRep.representative H.domain)
      (completed_tuple_mapsTo PRep.representative H.domain)
      (fun i w'' => (u0Spec i w'').symm) _ (length_le_maxWordLength p) p.2.val w' hw')
    (fun p q w' hw' => by
      have h := bSpec (p.2.val q) (p.1.val.get q) (get_mem_wordLetters p q) w'
      exact (congrArg norm h.symm).trans_le (hb _ _ (get_mem_wordLetters p q) w' hw'))
    w hw

/-- A norm is at most the exponential of its logarithmic growth. -/
theorem norm_le_exp_logPlusNorm (z : ℂ) : ‖z‖ ≤ Real.exp (logPlusNorm z) := by
  unfold logPlusNorm
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

theorem logPlusNorm_le_of_norm_le {z : ℂ} {B : ℝ} (h : ‖z‖ ≤ B) :
    logPlusNorm z ≤ Real.log (max 1 B) := by
  unfold logPlusNorm
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl h)

theorem log_max_one_mul_pow_le {C M : ℝ} (hM : 1 ≤ M) (K₀ : ℕ) :
    Real.log (max 1 (C * M ^ K₀)) ≤ Real.log (max 1 C) + K₀ * Real.log M := by
  have hMK : 1 ≤ M ^ K₀ := one_le_pow₀ hM
  have hmax : max 1 (C * M ^ K₀) ≤ max 1 C * M ^ K₀ := by
    apply max_le
    · calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ max 1 C * M ^ K₀ := mul_le_mul (le_max_left _ _) hMK zero_le_one
            (zero_le_one.trans (le_max_left _ _))
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hMK)
  have h1 : 0 < max 1 (C * M ^ K₀) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h2 : 0 < max 1 C := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h3 : 0 < M ^ K₀ := lt_of_lt_of_le one_pos hMK
  calc Real.log (max 1 (C * M ^ K₀)) ≤ Real.log (max 1 C * M ^ K₀) := Real.log_le_log h1 hmax
    _ = Real.log (max 1 C) + K₀ * Real.log M := by
        rw [Real.log_mul h2.ne' h3.ne', Real.log_pow]

/-- **Growth of an output raw on a family.** On a region of the band `j` where the members cover
their zero prefix and the letters of the completed words of `α` at the output's determination,
the zero-prefix tuple lies in a closed ball inside the operation's domain with jets at most
`D₀`, and the members' letters grow at most like `Kg` times the scale plus `Kg` times a fixed
nonnegative quantity `X`, the output's raw at `α` grows at most like a fixed multiple of the
same, once the scale exceeds one numerical threshold.
Source: `04-calculus.tex:288–306,623–640`. -/
theorem raw_growth_family (H : RegularOperation A B) (rm : Room A H.domain)
    {O : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι)
    (Eout : ∀ q, PacketEvaluation (core H rm) (fam.test q))
    (Emem : ∀ i q, PacketEvaluation (A.core i) (fam.test q))
    (sign : Bool) (j : Fin m) (α : Space j.val) (Reg : ι → Set ℂ)
    (hReg : ∀ q, Reg q ⊆ ((fam.test q).geometry.room sign j).domain)
    (X : ι → ℂ → ℝ) (hX : ∀ q z, 0 ≤ X q z)
    (hzP : ∀ q, Reg q ⊆ (Eout q).domain sign ⟨j.castSucc, α⟩)
    (hL : ∀ q i (ν : Space j.val), ((Emem i q).raw sign ⟨j.castSucc, ν⟩).lift =
      ((Eout q).raw sign ⟨j.castSucc, α⟩).lift)
    (hz0 : ∀ q i, Reg q ⊆ (Emem i q).domain sign ⟨j.castSucc, 0⟩)
    (hzb : ∀ q i, ∀ ν ∈ wordLetters A sign j.castSucc α i,
      Reg q ⊆ (Emem i q).domain sign ⟨j.castSucc, exponentCoordinates j.val ν⟩)
    {y₀ : ComplexSpace s} {ρ : ℝ} (ball : closedBall y₀ ρ ⊆ H.domain) {D₀ Kg : ℝ}
    (hD₀ : 0 ≤ D₀) (hKg : 0 ≤ Kg)
    (hadmit : ∀ q, ∀ z ∈ Reg q,
      (fun i => ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet [] z) ∈ closedBall y₀ ρ)
    (hbase : ∀ q i, ∀ z ∈ Reg q, ∀ w : List (ComplexDerivativeSlot (n + k)), 1 ≤ w.length →
      w.length ≤ O.derivatives.sup List.length →
        ‖((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet w z‖ ≤ D₀)
    (hgrow : ∀ q i, ∀ ν ∈ wordLetters A sign j.castSucc α i, ∀ z ∈ Reg q,
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ O.derivatives.sup List.length →
        logPlusNorm (((Emem i q).raw sign ⟨j.castSucc, exponentCoordinates j.val ν⟩).jet w z) ≤
          Kg * (((fam.test q).geometry.determination sign j).scale j z).re + Kg * X q z) :
    ∃ (Hs : RateThreshold m) (Kout : ℝ), 0 < Kout ∧
      (∀ e ∈ Hs.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q, ∀ z ∈ Reg q, Hs.Ready (fam.test q).path z.re → ∀ w ∈ O.derivatives,
        logPlusNorm (((Eout q).raw sign ⟨j.castSucc, α⟩).jet w z) ≤
          Kout * (((fam.test q).geometry.determination sign j).scale j z).re + Kout * X q z := by
  set r := O.derivatives.sup List.length with hr
  set K₀ := maxWordLength A sign j.castSucc α with hK₀
  obtain ⟨K, hK0, hKbound⟩ := exists_coefficient_jet_bound H.domain_open H.analytic ball (K₀ + 1)
    r (n + k) (M := D₀) hD₀
  obtain ⟨Cc, hCcdef⟩ : ∃ x : ℝ, x = (Fintype.card (CompletedPrefixTaylorIndex A sign j.castSucc α) : ℝ) *
      ((2 : ℝ) ^ r * K * ((2 : ℝ) ^ r) ^ K₀) := ⟨_, rfl⟩
  have hCc0 : 0 ≤ Cc := by rw [hCcdef]; positivity
  obtain ⟨Hs, hHs, hscale⟩ := exists_scale_threshold fam (max 0 (Real.log (max 1 Cc)))
  refine ⟨Hs, 1 + (K₀ : ℝ) * Kg, by positivity, hHs, ?_⟩
  intro q z hz hready w hw
  have hwlen : w.length ≤ r := Finset.le_sup (f := List.length) hw
  set Tsc := (((fam.test q).geometry.determination sign j).scale j z).re with hTsc
  have hT : max 0 (Real.log (max 1 Cc)) ≤ Tsc := hscale q sign j z (hReg q hz) hready
  have hT0 : 0 ≤ Tsc := (le_max_left _ _).trans hT
  have hTlog : Real.log (max 1 Cc) ≤ Tsc := (le_max_right _ _).trans hT
  have hXz := hX q z
  obtain ⟨M, hMdef⟩ : ∃ x : ℝ, x = Real.exp (Kg * Tsc + Kg * X q z) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    rw [hMdef]
    exact Real.one_le_exp (add_nonneg (mul_nonneg hKg hT0) (mul_nonneg hKg hXz))
  have hball := hadmit q z hz
  have hmain := raw_jet_le_at H rm (Eout q) (fun i => Emem i q) sign j.castSucc α (hzP q hz)
    (hL q) (fun i => hz0 q i hz) (fun i ν hν => hzb q i ν hν hz) (ball hball)
    (r := r) (K := K) (M := M) hK0 hM1
    (fun y V hV hxV hy hyU hjy p hp col w' hw' => by
      have hyx : y ((fam.test q).input z) =
          fun i => ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet [] z := funext fun i => hjy i []
      exact hKbound y V ((fam.test q).input z) hV hxV hy hyU (by rw [hyx]; exact hball)
        (fun i w'' h1 h2 => by rw [hjy i w'']; exact hbase q i z hz w'' h1 h2) p
        (Nat.lt_succ_of_le hp) col w' hw')
    (fun i ν hν w' hw' => by
      rw [hMdef]
      exact (norm_le_exp_logPlusNorm _).trans
        (Real.exp_le_exp.mpr (hgrow q i ν hν z hz w' hw')))
    w hwlen
  have hbound : ‖((Eout q).raw sign ⟨j.castSucc, α⟩).jet w z‖ ≤ Cc * M ^ K₀ := by
    refine hmain.trans (le_of_eq ?_)
    rw [hCcdef, mul_pow]
    ring
  have hlog := (logPlusNorm_le_of_norm_le hbound).trans (log_max_one_mul_pow_le (C := Cc) hM1 K₀)
  have hlogM : Real.log M = Kg * Tsc + Kg * X q z := by rw [hMdef, Real.log_exp]
  rw [hlogM] at hlog
  have hK₀0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  have hprod : (K₀ : ℝ) * Kg * X q z ≤ (1 + (K₀ : ℝ) * Kg) * X q z :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hXz
  calc _ ≤ Real.log (max 1 Cc) + (K₀ : ℝ) * (Kg * Tsc + Kg * X q z) := hlog
    _ ≤ Tsc + (K₀ : ℝ) * (Kg * Tsc + Kg * X q z) := add_le_add hTlog le_rfl
    _ = (1 + (K₀ : ℝ) * Kg) * Tsc + (K₀ : ℝ) * Kg * X q z := by ring
    _ ≤ (1 + (K₀ : ℝ) * Kg) * Tsc + (1 + (K₀ : ℝ) * Kg) * X q z := add_le_add le_rfl hprod

#print axioms completed_value_jet_le
#print axioms raw_jet_le_at
#print axioms raw_growth_family

end Hilbert16.CleanRoom.PositiveAnalytic
