import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.FlagGrowth
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Growth of the logarithms of a chart at a point of a flag evaluation

A flag evaluation of a chart along a test reads the logarithms and the backgrounds of the chart at the input of the
test, at the tag of the evaluation: they are representatives with that tag whose values are the determinations of the
geometry. In a room of a band the real parts of the logarithms of the nodes from the band on are within the error of
the reference logarithms, which are at most that of the band; the free coordinates of these nodes are at least one.
So, when the backgrounds have bounded first derivatives in the directions which are not early, the logarithm of the
band grows at the input with a constant of the bound and the flag alone.
Source: `02-flags.tex:17–49,289–407`; `04-calculus.tex:90–127,197–213,927–939`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The growth constant of a bound of the first derivatives of the backgrounds. -/
def memberGrowthConstant (F : FlagSignature m k) (D : ℝ) : ℝ :=
  (1 + D) * (1 + coefficientSize F) ^ m * Real.exp m + m

theorem memberGrowthConstant_pos (F : FlagSignature m k) {D : ℝ} (D0 : 0 ≤ D) : 0 < memberGrowthConstant F D := by
  have := coefficientSize_nonneg F
  unfold memberGrowthConstant
  positivity

/-- The bound of the recursion at a nonnegative level, when the scales are at most `exp (f + 1)`. -/
theorem recursion_le_growth (F : FlagSignature m k) {D f : ℝ} (D0 : 0 ≤ D) (f0 : 0 ≤ f) (p : ℕ) (hp : p ≤ m) :
    (1 + D) * (1 + coefficientSize F * Real.exp (f + 1)) ^ p ≤
      memberGrowthConstant F D * Real.exp (memberGrowthConstant F D * f) := by
  set s := coefficientSize F
  have s0 : 0 ≤ s := coefficientSize_nonneg F
  set E := Real.exp (f + 1)
  have E1 : 1 ≤ E := Real.one_le_exp (by linarith)
  have base : 1 + s * E ≤ (1 + s) * E := by nlinarith
  have base1 : 1 ≤ (1 + s) * E := by nlinarith
  have step1 : (1 + s * E) ^ p ≤ ((1 + s) * E) ^ m :=
    (pow_le_pow_left₀ (by positivity) base p).trans (pow_le_pow_right₀ base1 hp)
  have step2 : ((1 + s) * E) ^ m = (1 + s) ^ m * Real.exp m * Real.exp (m * f) := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_add, mul_one, Real.exp_add]
    ring
  set K := memberGrowthConstant F D
  have Kge : (1 + D) * (1 + s) ^ m * Real.exp m ≤ K := by
    show _ ≤ (1 + D) * (1 + coefficientSize F) ^ m * Real.exp m + m
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have Km : (m : ℝ) ≤ K := by
    show _ ≤ (1 + D) * (1 + coefficientSize F) ^ m * Real.exp m + m
    have : 0 ≤ (1 + D) * (1 + coefficientSize F) ^ m * Real.exp m := by positivity
    linarith
  have expo : Real.exp (m * f) ≤ Real.exp (K * f) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right Km f0)
  calc (1 + D) * (1 + s * E) ^ p ≤ (1 + D) * ((1 + s) ^ m * Real.exp m * Real.exp (m * f)) := by
        rw [← step2]
        exact mul_le_mul_of_nonneg_left step1 (by linarith)
    _ = (1 + D) * (1 + s) ^ m * Real.exp m * Real.exp (m * f) := by ring
    _ ≤ K * Real.exp (K * f) := mul_le_mul Kge expo (Real.exp_pos _).le (memberGrowthConstant_pos F D0).le

/-- At a point of a room of a band of a test where a flag evaluation of the chart has a given tag, with reference
logarithms `g` of which the band is the largest from the band on and nonnegative, and with an error at most one, the
logarithm of the band grows at the input with a constant of a bound `D` of the first derivatives of the backgrounds in
the directions which are not early. Source: `02-flags.tex:17–49,289–407`; `04-calculus.tex:90–127,197–213`. -/
theorem flagEvaluation_growth {C : PacketCore Tag F n b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (ev : PacketFlagEvaluation C T) {sign : Bool} {j : Fin m} {τ : Tag} (lift : ev.lift sign j = τ) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) {x : ComplexSpace (n + k)} (input : T.input z = x)
    {g : Fin m → ℝ} (values : ∀ l, T.path.referenceLog l z.re = g l) (err : T.geometry.error.value z.re ≤ 1)
    {D : ℝ} (D0 : 0 ≤ D)
    (bg : ∀ l, j ≤ l → ∀ r : RepresentativeAt (C.background sign j l) τ x, ∀ v : ComplexSpace (n + k),
      (∀ l', F.freeNode l' < j → v (Fin.natAdd n l') = 0) →
        ‖fderiv ℝ ((C.background sign j l).value r.representative) x v‖ ≤ D * ‖v‖)
    (f0 : 0 ≤ g j) (ordered : ∀ l, j ≤ l → g l ≤ g j) :
    ∀ r : RepresentativeAt (C.logarithm sign j j) τ x,
      GrowthAt F ((C.logarithm sign j j).value r.representative) x j (memberGrowthConstant F D) (g j) := by
  classical
  set f := g j
  -- the representatives of the evaluation at the input
  have repL (l : Fin m) : ∃ r : RepresentativeAt (C.logarithm sign j l) τ x,
      (C.logarithm sign j l).value r.representative x = (T.geometry.determination sign j).logarithm l z := by
    obtain ⟨V, r, openV, zW, tag, reads⟩ := (ev.logarithm sign j l).locally_represented z hz
    obtain ⟨inDom, jets⟩ := reads z ⟨zW, hz⟩
    have tagτ : (C.logarithm sign j l).tag r = τ := by rw [tag, ev.logarithm_lift, lift]
    rw [input] at inDom
    refine ⟨⟨r, inDom, tagτ⟩, ?_⟩
    have h := jets []
    rw [ev.logarithm_identity sign j l z hz] at h
    rw [h]
    simp only [complexIndependentJet, input]
  have repB (l : Fin m) : ∃ r : RepresentativeAt (C.background sign j l) τ x, True := by
    obtain ⟨V, r, openV, zW, tag, reads⟩ := (ev.background sign j l).locally_represented z hz
    obtain ⟨inDom, -⟩ := reads z ⟨zW, hz⟩
    have tagτ : (C.background sign j l).tag r = τ := by rw [tag, ev.background_lift, lift]
    rw [input] at inDom
    exact ⟨⟨r, inDom, tagτ⟩, trivial⟩
  choose L hL using repL
  choose B _ using repB
  -- the real parts of the logarithms of the nodes from the band on
  have real (l : Fin m) (jl : j ≤ l) :
      |((C.logarithm sign j l).value (L l).representative x).re - g l| ≤ 1 := by
    rw [hL l, ← values l]
    exact (T.geometry.angular_real sign j l z jl hz).trans err
  have scale (l : Fin m) (jl : j ≤ l) :
      ‖Complex.exp ((C.logarithm sign j l).value (L l).representative x)‖ ≤ Real.exp (f + 1) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have h := real l jl
    have o := ordered l jl
    rw [abs_le] at h
    linarith [h.2]
  have identity := C.flag_identity sign j τ x L B
  have free (l : Fin k) (jl : j ≤ F.freeNode l) : 1 ≤ ‖x (Fin.natAdd n l)‖ := by
    have e : (L (F.freeNode l)).value =
        (C.logarithm sign j (F.freeNode l)).value (L (F.freeNode l)).representative x := rfl
    rw [← identity.1 l, e, Complex.norm_exp]
    refine Real.one_le_exp ?_
    have h := real (F.freeNode l) jl
    have start : (T.geometry.room sign j).start < z.re := hz.1
    have pos := T.geometry.reference_positive sign j (F.freeNode l) z.re start
    rw [values] at pos
    rw [abs_le] at h
    linarith [h.1]
  obtain ⟨vanish, boundD⟩ := flagLog_derivatives C L B D0 (Real.exp_pos _).le (fun l jl v early => bg l jl (B l) v early) scale
    free j le_rfl
  -- any representative with the tag agrees near the input with the one of the evaluation
  intro r
  have overlap : (C.logarithm sign j j).value r.representative =ᶠ[𝓝 x]
      (C.logarithm sign j j).value (L j).representative := by
    filter_upwards [((C.logarithm sign j j).domain_open _).mem_nhds r.contains,
      ((C.logarithm sign j j).domain_open _).mem_nhds (L j).contains] with y hy hy'
    exact (C.logarithm sign j j).overlap r.representative (L j).representative
      (r.same_lift.trans (L j).same_lift.symm) ⟨hy, hy'⟩
  refine GrowthAt.congr_eventually overlap ⟨?_, fun v ord late => vanish v ord late, fun v early => ?_⟩
  · exact (((C.logarithm sign j j).smooth _).contDiffAt
      (((C.logarithm sign j j).domain_open _).mem_nhds (L j).contains)).differentiableAt (by simp)
  · refine (boundD v early).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact recursion_le_growth F D0 f0 _ (Nat.sub_le _ _)

#print axioms recursion_le_growth
#print axioms flagEvaluation_growth

end Hilbert16.CleanRoom
