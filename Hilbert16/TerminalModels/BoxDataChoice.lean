import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.CompactAnalyticDefinability
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinableComposition
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.DefinableMetric
import Hilbert16.Preparation.DefinablePolynomialFamilies
import Hilbert16.Preparation.DistinctCenterRecenterCovers
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ActualScalarDefinability
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.ScalarSubdivision.AnalyticRoomCuts
import Hilbert16.ScalarSubdivision.DefinableComplexProducts
import Hilbert16.ScalarSubdivision.DefinableLimits
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.TerminalModels.ContactChartPieces
import Hilbert16.TerminalModels.Pending.DefinableChoice
/-! # Definable parameter-only data of a terminal box

The actual scalar of a piece is definable, and a bounded analytic factor is
definable on the real points of its admitted ball, which have compact closure
inside the larger room. Hence the parameter-only data that represent the
actual scalar through the factor form a definable family, and a definable
choice gives globally subanalytic ordinary inputs and profile coefficients.
Source: 09-subdivision.tex:50–67,384–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

/-- A bounded analytic field is definable on the real points of a ball whose
double lies in its domain. -/
theorem realValue_definable_on_ball {r : ℕ} (E : BoundedAnalyticField r)
    (C : ComplexSpace r) {R : ℝ} (hR : 0 < R)
    (hroom : Metric.ball C (2 * R) ⊆ E.domain) :
    GloballySubanalyticOn {y : Space r | complexify y ∈ Metric.ball C R} E.realValue := by
  set S : Set (Space r) := {y | complexify y ∈ Metric.ball C R} with hSdef
  have hS : GloballySubanalytic S := globallySubanalytic_complexBall C hR
  have hcont : Continuous (@complexify r) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  have hclosed : closure S ⊆ {y | complexify y ∈ Metric.closedBall C R} :=
    closure_minimal (fun y hy => Metric.ball_subset_closedBall hy)
      (Metric.isClosed_closedBall.preimage hcont)
  have hbounded : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨‖C‖ + R, fun y hy => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have hj : dist (complexify y j) (C j) < R :=
      (dist_le_pi_dist (complexify y) C j).trans_lt hy
    have hCj : ‖C j‖ ≤ ‖C‖ := norm_le_pi_norm C j
    have hyj : ‖y j‖ = ‖complexify y j‖ := by
      simp [complexify, Real.norm_eq_abs, Complex.norm_real]
    rw [hyj]
    calc ‖complexify y j‖ ≤ ‖complexify y j - C j‖ + ‖C j‖ := norm_le_norm_sub_add _ _
      _ ≤ R + ‖C‖ := by
        rw [← dist_eq_norm]
        linarith
      _ = ‖C‖ + R := add_comm _ _
  have hK : IsCompact (closure S) := hbounded.isCompact_closure
  refine Hilbert16.Preparation.IsCompact.globallySubanalyticOn_subset_of_analyticOnNhd hK
    subset_closure hS ?_
  intro y hy
  apply boundedField_realValue_analytic
  apply hroom
  have hy' := hclosed hy
  rw [mem_ofPred_eq, Metric.mem_closedBall] at hy'
  rw [Metric.mem_ball]
  linarith

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The pointwise conditions on candidate parameter-only data `(o, b, α)` at a
physical point `x` of a terminal box: profile smallness, the factor ball, the
scalar identity and the nozero lower bound. -/
def BoxDataAt (P : ScalarIdentityPiece A) {k n : ℕ} (E : BoundedAnalyticField (k + n + 1))
    (C : ComplexSpace (k + n + 1)) (R : ℝ) (r : Fin n → ℚ) (lam : ℚ) (ε c : ℝ)
    (o : Space k) (b : Space n) (α : ℝ) (x : Space (a + 2)) : Prop :=
  (∀ j, |b j * Real.rpow (P.coordinate x).1 (r j : ℝ)| < ε) ∧
    complexify (Fin.append (Fin.append o (fun j => b j * Real.rpow (P.coordinate x).1 (r j : ℝ)))
      (fun _ : Fin 1 => (P.coordinate x).2)) ∈ Metric.ball C R ∧
    P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) =
      α * Real.rpow (P.coordinate x).1 (lam : ℝ) *
        E.realValue (Fin.append (Fin.append o
          (fun j => b j * Real.rpow (P.coordinate x).1 (r j : ℝ)))
          (fun _ : Fin 1 => (P.coordinate x).2)) ∧
    c ≤ |E.realValue (Fin.append (Fin.append o
          (fun j => b j * Real.rpow (P.coordinate x).1 (r j : ℝ)))
          (fun _ : Fin 1 => (P.coordinate x).2))|

/-- Parameter tuples `p` with candidate data `(o, b)` admitting one positive
amplitude for which every point of the fiber satisfies `BoxDataAt`. -/
def boxDataSet (P : ScalarIdentityPiece A) {k n : ℕ} (E : BoundedAnalyticField (k + n + 1))
    (C : ComplexSpace (k + n + 1)) (R : ℝ) (r : Fin n → ℚ) (lam : ℚ) (ε c : ℝ) :
    Set (Space (a + (k + n))) :=
  {v | ∃ α : ℝ, 0 < α ∧ ∀ x ∈ P.region,
    (fun i => x (Fin.castAdd 2 i)) = (fun i => v (Fin.castAdd (k + n) i)) →
      BoxDataAt P E C R r lam ε c (fun i => v (Fin.natAdd a (Fin.castAdd n i)))
        (fun j => v (Fin.natAdd a (Fin.natAdd k j))) α x}


/-- The admissible parameter-only data of a terminal box form a definable set. -/
theorem boxDataSet_definable (P : ScalarIdentityPiece A) {k n : ℕ}
    (E : BoundedAnalyticField (k + n + 1)) (C : ComplexSpace (k + n + 1)) {R : ℝ}
    (hR : 0 < R) (hroom : Metric.ball C (2 * R) ⊆ E.domain) (r : Fin n → ℚ) (lam : ℚ)
    (ε c : ℝ) : GloballySubanalytic (boxDataSet P E C R r lam ε c) := by
  classical
  -- Ambient coordinates: the data tuple `v`, the amplitude, and a physical point.
  let K := a + (k + n)
  let iv : Fin K → Fin ((K + 1) + (a + 2)) := fun i => Fin.castAdd (a + 2) (Fin.castSucc i)
  let iα : Fin ((K + 1) + (a + 2)) := Fin.castAdd (a + 2) (Fin.last K)
  let ix : Fin (a + 2) → Fin ((K + 1) + (a + 2)) := fun i => Fin.natAdd (K + 1) i
  let xOf : Space ((K + 1) + (a + 2)) → Space (a + 2) := fun u i => u (ix i)
  let τf : Space ((K + 1) + (a + 2)) → ℝ := fun u => (P.coordinate (xOf u)).1
  let zf : Space ((K + 1) + (a + 2)) → ℝ := fun u => (P.coordinate (xOf u)).2
  let of : Space ((K + 1) + (a + 2)) → Space k :=
    fun u i => u (iv (Fin.natAdd a (Fin.castAdd n i)))
  let Xf : Space ((K + 1) + (a + 2)) → Space n :=
    fun u j => u (iv (Fin.natAdd a (Fin.natAdd k j))) * Real.rpow (τf u) (r j : ℝ)
  let args : Space ((K + 1) + (a + 2)) → Space (k + n + 1) :=
    fun u => Fin.append (Fin.append (of u) (Xf u)) (fun _ : Fin 1 => zf u)
  let gf : Space ((K + 1) + (a + 2)) → ℝ := fun u => E.realValue (args u)
  let sf : Space ((K + 1) + (a + 2)) → ℝ :=
    fun u => P.scalar (fun i => xOf u (Fin.castAdd 2 i)) (P.coordinate (xOf u))
  let B0 : Set (Space ((K + 1) + (a + 2))) := {u | xOf u ∈ P.region}
  have hB0 : GloballySubanalytic B0 := P.region_definable.coordinatePreimage ix
  have hτ : GloballySubanalyticOn B0 τf := by
    have h := P.coordinate_definable 0
    simp only at h
    exact h.coordinatePreimage ix
  have hz : GloballySubanalyticOn B0 zf := by
    have h := P.coordinate_definable 1
    simp only [one_ne_zero, ↓reduceIte] at h
    exact h.coordinatePreimage ix
  have hs : GloballySubanalyticOn B0 sf :=
    (ScalarIdentityPiece.actual_scalar_definable P).coordinatePreimage ix
  have hcoord (i : Fin ((K + 1) + (a + 2))) : GloballySubanalyticOn B0 (fun u => u i) :=
    GloballySubanalyticOn.coordinate hB0 i
  have hτpos : ∀ u ∈ B0, 0 ≤ τf u := fun u hu => (P.positive_clock _ hu).le
  have hX (j : Fin n) : GloballySubanalyticOn B0 (fun u => Xf u j) :=
    globallySubanalyticOn_mul (hcoord _) (globallySubanalyticOn_rpow_rat hτ hτpos (r j))
  have hargs (i : Fin (k + n + 1)) : GloballySubanalyticOn B0 (fun u => args u i) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simpa only [args, Fin.append_left, of] using hcoord (iv (Fin.natAdd a (Fin.castAdd n i)))
      · simpa only [args, Fin.append_left, Fin.append_right] using hX j
    · simpa only [args, Fin.append_right] using hz
  let B1 : Set (Space ((K + 1) + (a + 2))) :=
    {u | u ∈ B0 ∧ dist (fun i => (args u i : ℂ)) C < R}
  have hB1 : GloballySubanalytic B1 :=
    globallySubanalytic_complex_ball hB0 (fun i u => args u i) hargs C hR
  have hB10 : B1 ⊆ B0 := fun u hu => hu.1
  have hg : GloballySubanalyticOn B1 gf :=
    (realValue_definable_on_ball E C hR hroom).comp hB1 args
      (fun i => globallySubanalyticOn_mono (hargs i) hB1 hB10) (fun u hu => hu.2)
  have hC1 : GloballySubanalytic {u | ∀ j, u ∈ {u | u ∈ B1 ∧ |Xf u j| < ε}} :=
    globallySubanalytic_forall_fin _ fun j =>
      globallySubanalytic_lt (globallySubanalyticOn_abs
        (globallySubanalyticOn_mono (hX j) hB1 hB10)) (GloballySubanalyticOn.const hB1 ε)
  have hC2 : GloballySubanalytic
      {u | u ∈ B1 ∧ sf u - u iα * Real.rpow (τf u) (lam : ℝ) * gf u = 0} :=
    (globallySubanalyticOn_sub (globallySubanalyticOn_mono hs hB1 hB10)
      (globallySubanalyticOn_mul (globallySubanalyticOn_mul
        (globallySubanalyticOn_mono (hcoord iα) hB1 hB10)
        (globallySubanalyticOn_mono (globallySubanalyticOn_rpow_rat hτ hτpos lam) hB1 hB10))
        hg)).eq_const 0
  have hC3 : GloballySubanalytic {u | u ∈ B1 ∧ c ≤ |gf u|} :=
    GloballySubanalyticOn.le_locus hB1 (GloballySubanalyticOn.const hB1 c)
      (globallySubanalyticOn_abs hg)
  let Peq : Set (Space ((K + 1) + (a + 2))) :=
    {u | ∀ i : Fin a, u ∈ {u : Space ((K + 1) + (a + 2)) |
      u ∈ univ ∧ u (ix (Fin.castAdd 2 i)) - u (iv (Fin.castAdd (k + n) i)) = 0}}
  have hPeq : GloballySubanalytic Peq :=
    globallySubanalytic_forall_fin _ fun i =>
      (globallySubanalyticOn_sub (GloballySubanalyticOn.coordinate (globallySubanalytic_univ _) _)
        (GloballySubanalyticOn.coordinate (globallySubanalytic_univ _) _)).eq_const 0
  let Q : Set (Space ((K + 1) + (a + 2))) :=
    {u | u ∈ B0 → u ∈ Peq →
      u ∈ ({u | ∀ j, u ∈ {u | u ∈ B1 ∧ |Xf u j| < ε}} ∩
        {u | u ∈ B1 ∧ sf u - u iα * Real.rpow (τf u) (lam : ℝ) * gf u = 0}) ∩
        {u | u ∈ B1 ∧ c ≤ |gf u|}}
  have hQ : GloballySubanalytic Q :=
    globallySubanalytic_imp hB0 (globallySubanalytic_imp hPeq ((hC1.inter hC2).inter hC3))
  let T' : Set (Space (K + 1)) :=
    {w | 0 < w (Fin.last K)} ∩ {w | ∃ x : Space (a + 2), Fin.append w x ∈ Qᶜ}ᶜ
  have hT' : GloballySubanalytic T' := by
    have h := (GloballySubanalytic.polynomial (MvPolynomial.X (Fin.last K))).inter
      (globallySubanalytic_exists_tuple hQ.compl).compl
    simpa only [MvPolynomial.eval_X] using h
  have hT : GloballySubanalytic {v : Space K | ∃ α : ℝ, Fin.snoc v α ∈ T'} := hT'.projection
  convert hT using 1
  have hx (v : Space K) (α : ℝ) (x : Space (a + 2)) :
      xOf (Fin.append (Fin.snoc v α : Space (K + 1)) x) = x := by
    funext i
    simp only [xOf, ix, Fin.append_right]
  have hv (v : Space K) (α : ℝ) (x : Space (a + 2)) (i : Fin K) :
      Fin.append (Fin.snoc v α : Space (K + 1)) x (iv i) = v i := by
    simp only [iv, Fin.append_left, Fin.snoc_castSucc]
  have hα (v : Space K) (α : ℝ) (x : Space (a + 2)) :
      Fin.append (Fin.snoc v α : Space (K + 1)) x iα = α := by
    simp only [iα, Fin.append_left, Fin.snoc_last]
  have hxi (v : Space K) (α : ℝ) (x : Space (a + 2)) (i : Fin (a + 2)) :
      Fin.append (Fin.snoc v α : Space (K + 1)) x (ix i) = x i := by
    simp only [ix, Fin.append_right]
  ext v
  simp only [boxDataSet, BoxDataAt, T', Q, Peq, B0, B1, mem_ofPred_eq, mem_inter_iff,
    mem_compl_iff, mem_univ, true_and, not_exists, not_not, Fin.snoc_last]
  simp only [args, Xf, of, gf, sf, τf, zf, hx, hv, hα, hxi, sub_eq_zero]
  refine exists_congr fun α => and_congr_right fun _ => ?_
  constructor
  · intro h x hx' heq
    obtain ⟨h1, h2, h3, h4⟩ := h x hx' (funext heq)
    exact ⟨⟨fun j => ⟨⟨hx', h2⟩, h1 j⟩, ⟨hx', h2⟩, h3⟩, ⟨hx', h2⟩, h4⟩
  · intro h x hx' heq
    obtain ⟨⟨hC1, hC2⟩, hC3⟩ := h x hx' (fun i => congrFun heq i)
    exact ⟨fun j => (hC1 j).2, hC2.1.2, hC2.2, hC3.2⟩


/-- The data of a terminal box satisfy `BoxDataAt` at each of its points. -/
theorem boxDataAt_of_form {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    {c : ℝ} {x : Space (a + 2)} (hx : x ∈ P.region)
    (hbound : c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|) :
    BoxDataAt P N.factor.field N.factor.center N.factor.radius N.profiles.clockPower
      N.clockPower ε c (N.factor.ordinary (fun j => x (Fin.castAdd 2 j)))
      (fun j => N.profiles.coefficient j (fun j => x (Fin.castAdd 2 j)))
      (N.amplitude (fun j => x (Fin.castAdd 2 j))) x := by
  have hX : N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1 =
      fun j => N.profiles.coefficient j (fun j => x (Fin.castAdd 2 j)) *
        Real.rpow (P.coordinate x).1 (N.profiles.clockPower j : ℝ) := by
    funext j
    simp only [ScalarProfiles.value, Real.rpow_eq_pow, Real.one_rpow, mul_one]
  have hsmall := N.profile_small x hx
  have hroom := N.room x hx
  have hid := N.identity x hx
  dsimp only at hid
  rw [hX] at hsmall hroom hid hbound
  refine ⟨hsmall, hroom, ?_, hbound⟩
  rw [Prod.mk.eta] at hid
  exact hid

/-- A nozero terminal box has a representation, on the same piece and at the
same tolerance, whose ordinary inputs and profile coefficients are globally
subanalytic. Source: 09-subdivision.tex:50–67 (prepared coefficient data are
globally subanalytic), 384–401 (prepare the bounded coefficient data before
the contact refinement). -/
theorem exists_definable_nozero_box {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x ∈ P.region,
      c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|) :
    ∃ (N' : TerminalBoxForm P ε) (c' : ℝ), 0 < c' ∧
      (∀ x ∈ P.region,
        c' ≤ |N'.factor.value (fun j => x (Fin.castAdd 2 j))
          (N'.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
          (P.coordinate x).2|) ∧
      (∀ k, GloballySubanalyticOn univ (fun p => N'.factor.ordinary p k)) ∧
      (∀ j, GloballySubanalyticOn univ (fun p => N'.profiles.coefficient j p)) := by
  classical
  set k := N.factor.ordinaryCount
  set n := N.profiles.count
  have hT := boxDataSet_definable P N.factor.field N.factor.center N.factor.radius_positive
    N.factor.larger_room N.profiles.clockPower N.clockPower ε c
  obtain ⟨σ, hσdef, hσ⟩ := exists_definable_choice hT
  -- The original data witness every fiber.
  have hmem (p : Space a) : Fin.append p (σ p) ∈
      boxDataSet P N.factor.field N.factor.center N.factor.radius N.profiles.clockPower
        N.clockPower ε c := by
    refine hσ p (Fin.append (N.factor.ordinary p) (fun j => N.profiles.coefficient j p)) ?_
    refine ⟨if 0 < N.amplitude p then N.amplitude p else 1, by split_ifs <;> linarith, ?_⟩
    intro x hx hpx
    have hp : (fun i => x (Fin.castAdd 2 i)) = p := by
      rw [hpx]
      funext i
      simp only [Fin.append_left]
    have hpos : 0 < N.amplitude p := hp ▸ N.amplitude_positive x hx
    have h := boxDataAt_of_form N hx (hbound x hx)
    rw [hp] at h
    simp only [Fin.append_right, Fin.append_left, hpos, ↓reduceIte]
    exact h
  choose α hα hdata using hmem
  let o : Space a → Space k := fun p i => σ p (Fin.castAdd n i)
  let b : Space a → Space n := fun p j => σ p (Fin.natAdd k j)
  have hdata' (x : Space (a + 2)) (hx : x ∈ P.region) :
      BoxDataAt P N.factor.field N.factor.center N.factor.radius N.profiles.clockPower
        N.clockPower ε c (o (fun i => x (Fin.castAdd 2 i))) (b (fun i => x (Fin.castAdd 2 i)))
        (α (fun i => x (Fin.castAdd 2 i))) x := by
    have h := hdata (fun i => x (Fin.castAdd 2 i)) x hx (by funext i; simp only [Fin.append_left])
    simpa only [Fin.append_right] using h
  let profiles' : ScalarProfiles a :=
    { count := n
      coefficient := fun j p => b p j
      clockPower := N.profiles.clockPower
      statePower := N.profiles.statePower
      nonconstant := N.profiles.nonconstant }
  let factor' : ScalarFactor a profiles'.count :=
    { ordinaryCount := k
      ordinary := o
      center := N.factor.center
      radius := N.factor.radius
      radius_positive := N.factor.radius_positive
      field := N.factor.field
      larger_room := N.factor.larger_room }
  have hX (x : Space (a + 2)) : profiles'.value (fun j => x (Fin.castAdd 2 j))
      (P.coordinate x).1 1 = fun j => b (fun i => x (Fin.castAdd 2 i)) j *
        Real.rpow (P.coordinate x).1 (N.profiles.clockPower j : ℝ) := by
    funext j
    simp only [profiles', ScalarProfiles.value, Real.rpow_eq_pow, Real.one_rpow, mul_one]
  have hval (x : Space (a + 2)) (X : Space n) (z : ℝ) :
      factor'.value (fun j => x (Fin.castAdd 2 j)) X z =
        N.factor.field.realValue (Fin.append (Fin.append (o (fun i => x (Fin.castAdd 2 i))) X)
          (fun _ : Fin 1 => z)) := rfl
  let N' : TerminalBoxForm P ε :=
    { profiles := profiles'
      pure_time := N.pure_time
      factor := factor'
      amplitude := α
      amplitude_positive := fun x _ => hα _
      clockPower := N.clockPower
      profile_small := fun x hx j => by
        rw [hX]
        exact (hdata' x hx).1 j
      room := fun x hx => by
        rw [hX]
        exact (hdata' x hx).2.1
      identity := fun x hx => by
        dsimp only
        rw [hX, hval, ← (hdata' x hx).2.2.1, Prod.mk.eta]
      alternative := Or.inl ⟨c, hc, fun x hx => by
        rw [hX, hval]
        exact (hdata' x hx).2.2.2⟩ }
  refine ⟨N', c, hc, fun x hx => ?_, fun i => hσdef (Fin.castAdd n i),
    fun j => hσdef (Fin.natAdd k j)⟩
  change c ≤ |factor'.value _ (profiles'.value _ _ 1) _|
  rw [hX, hval]
  exact (hdata' x hx).2.2.2


end Hilbert16.TerminalModels
