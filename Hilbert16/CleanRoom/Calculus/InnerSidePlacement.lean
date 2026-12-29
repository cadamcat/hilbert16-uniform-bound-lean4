import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.BarrierVertical
/-! # Points of the inner part below the side of another geometry

A point of the inner part of the fringe of a band, where the barrier at a weight `A₁` and the power `2` is at least
`-1`, lies below the side of every geometry with the same band logarithms there whose side weight is well below `A₁`:
the barrier of that geometry at its own weight and power exceeds the error there. The power `2` is the lowest power of
a geometry, and at a band logarithm of real part at least `10` and imaginary part at most `π / 2` in size a higher power
lowers the real part of the power term. The band logarithms of two tests agree at a point with the same input and the
same lifts.
Source: `02-flags.tex:581–634,672–690`; `03-separation.tex:50–56,106–109`; `04-calculus.tex:90–100`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods

/-! ### The band logarithms of two tests at a point with the same input and lifts -/

section Transfer

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- Two evaluations of one lifted function with the same lift have the same value at a point of both domains with the
same input. -/
theorem liftedEvaluation_value_eq {d : ℕ} {g : LiftedFunction Tag d} {D₁ D₂ : Set ℂ}
    {input₁ input₂ : ℂ → ComplexSpace d} (E₁ : LiftedEvaluation g D₁ input₁) (E₂ : LiftedEvaluation g D₂ input₂)
    (hlift : E₁.lift = E₂.lift) {z : ℂ} (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂) (hinput : input₁ z = input₂ z) :
    E₁.jet [] z = E₂.jet [] z := by
  obtain ⟨W₁, r₁, -, hzW₁, htag₁, hrep₁⟩ := E₁.locally_represented z hz₁
  obtain ⟨W₂, r₂, -, hzW₂, htag₂, hrep₂⟩ := E₂.locally_represented z hz₂
  have h1 := hrep₁ z ⟨hzW₁, hz₁⟩
  have h2 := hrep₂ z ⟨hzW₂, hz₂⟩
  have htag : g.tag r₁ = g.tag r₂ := by rw [htag₁, htag₂, hlift]
  have hmem : input₁ z ∈ g.domain r₁ ∩ g.domain r₂ := by
    refine ⟨h1.1, ?_⟩
    rw [hinput]
    exact h2.1
  have hjet1 : E₁.jet [] z = g.value r₁ (input₁ z) := h1.2 []
  have hjet2 : E₂.jet [] z = g.value r₂ (input₂ z) := h2.2 []
  rw [hjet1, hjet2, g.overlap r₁ r₂ htag hmem, hinput]

/-- **The band logarithms of two tests agree** at a point of their rooms of a band where the inputs agree, when the
evaluations have the same lifts. -/
theorem logarithm_eq_of_same_input_lift {R R' : PacketRequest m n k b} {O : PacketTest F n b R}
    {T : PacketTest F n b R'} (EO : PacketEvaluation C O) (ET : PacketEvaluation C T) {sign : Bool} {j : Fin m}
    {z : ℂ} (hzO : z ∈ (O.geometry.room sign j).domain) (hzT : z ∈ (T.geometry.room sign j).domain)
    (hinput : T.input z = O.input z) (hlift : ET.lift = EO.lift) (l : Fin m) :
    (T.geometry.determination sign j).logarithm l z = (O.geometry.determination sign j).logarithm l z := by
  have hl : (ET.logarithm sign j l).lift = (EO.logarithm sign j l).lift := by
    rw [ET.logarithm_lift, EO.logarithm_lift, hlift]
  rw [← ET.logarithm_identity sign j l z hzT, ← EO.logarithm_identity sign j l z hzO]
  exact liftedEvaluation_value_eq (ET.logarithm sign j l) (EO.logarithm sign j l) hl hzT hzO hinput

end Transfer

variable {m k : ℕ} {F : FlagSignature m k}

/-! ### The power term -/

/-- The argument of a number of real part at least `10` is at most a tenth of its imaginary part in size, with the same
sign. -/
theorem abs_arg_le_of_re_ge (f : ℂ) (hre : 10 ≤ f.re) : |Complex.arg f| ≤ |f.im| / 10 := by
  have hpos : 0 < f.re := by linarith
  have hlt : |Complex.arg f| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos)
  have htan := Complex.tan_arg f
  rcases le_or_gt 0 (Complex.arg f) with h0 | h0
  · have him0 : 0 ≤ f.im := Complex.arg_nonneg_iff.mp h0
    rw [abs_of_nonneg h0, abs_of_nonneg him0]
    have hle := Real.le_tan h0 (by rw [abs_of_nonneg h0] at hlt; exact hlt)
    rw [htan] at hle
    calc Complex.arg f ≤ f.im / f.re := hle
      _ ≤ f.im / 10 := div_le_div_of_nonneg_left him0 (by norm_num) hre
  · have him0 : f.im < 0 := Complex.arg_neg_iff.mp h0
    rw [abs_of_neg h0, abs_of_neg him0]
    have hle := Real.le_tan (neg_nonneg.mpr h0.le) (by rw [abs_of_neg h0] at hlt; exact hlt)
    rw [Real.tan_neg, htan] at hle
    calc -Complex.arg f ≤ -(f.im / f.re) := hle
      _ = -f.im / f.re := by ring
      _ ≤ -f.im / 10 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hre

/-! ### The barrier of another geometry on the inner part -/

variable {P P' : FreePath F}

/-- The band logarithm of a point of the room at a nonnegative height, far out, has real part at least `10` and
imaginary part at most `π / 2` in size. -/
theorem band_logarithm_bounds (O : AngularGeometry P) {sign : Bool} {j : Fin m} {u v : ℝ}
    (hz : atHeight sign u v ∈ (O.room sign j).domain) (h0 : 0 ≤ v) (herr : O.error.value u ≤ 1 / 10)
    (hlog : 11 ≤ P.referenceLog j u) :
    10 ≤ ((O.determination sign j).logarithm j (atHeight sign u v)).re ∧
      |((O.determination sign j).logarithm j (atHeight sign u v)).im| ≤ Real.pi / 2 := by
  have hr := O.angular_real sign j j (atHeight sign u v) le_rfl hz
  rw [ec_atHeight_re] at hr
  refine ⟨by linarith [(abs_le.mp hr).1], ?_⟩
  have hnn := ec_phase_nonneg O (l := j) hz le_rfl h0 (by linarith)
  have hlt := ec_phase_lt_pi_div_two O (l := j) hz le_rfl (by linarith)
  have hσ : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
  have habs : |((O.determination sign j).logarithm j (atHeight sign u v)).im| = ecPhase O sign j j u v := by
    rw [← abs_of_nonneg hnn]
    unfold ecPhase
    rw [abs_mul, hσ, one_mul]
  rw [habs]
  exact hlt.le

end Hilbert16.CleanRoom.Cleanup
