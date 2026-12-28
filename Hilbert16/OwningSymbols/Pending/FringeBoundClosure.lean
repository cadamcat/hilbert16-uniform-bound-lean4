import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.PacketCalculus.AmbientJetBounds
import Hilbert16.PacketCalculus.AmbientJetProducts
import Hilbert16.PacketCalculus.LiftedDerivatives
/-!
# Closure of fringe bounds

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Set Filter

/-- Independent jets of a constant multiple, on an open set where `f` is smooth. -/
private theorem complexIndependentJet_const_mul_on {d : ℕ}
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (c : ℂ)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => c * f y) x =
      c * complexIndependentJet word f x := by
  induction word generalizing x with
  | nil => rfl
  | cons slot rest ih =>
      have hlocal : complexIndependentJet rest (fun y => c * f y) =ᶠ[nhds x]
          (fun y => c * complexIndependentJet rest f y) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih hy
      have hdf : DifferentiableAt ℝ (complexIndependentJet rest f) x :=
        ((independentJet_smooth hU hf rest).contDiffAt (hU.mem_nhds hx)).differentiableAt
          (by simp)
      change fderiv ℝ (complexIndependentJet rest (fun y => c * f y)) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1)) =
        c * fderiv ℝ (complexIndependentJet rest f) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1))
      rw [hlocal.fderiv_eq, fderiv_const_mul hdf c]
      simp only [smul_apply, smul_eq_mul]

/-- Sums of jet-bounded smooth functions. -/
private theorem jetBound_add_on {d : ℕ} {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {x : ComplexSpace d}
    (hx : x ∈ U) {N : ℕ} {A B : ℝ} (hfA : JetBound f x N A) (hgB : JetBound g x N B) :
    JetBound (fun y => f y + g y) x N (A + B) := by
  intro w hw
  rw [independentJet_add hU hf hg w hx]
  exact (norm_add_le _ _).trans (add_le_add (hfA w hw) (hgB w hw))

/-- Products of jet-bounded smooth functions. Exponents are carried by the caller;
the constant picks up `2 ^ N`. -/
private theorem jetBound_mul_on {d : ℕ} {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {x : ComplexSpace d}
    (hx : x ∈ U) {N : ℕ} {A B : ℝ} (hfA : JetBound f x N A) (hgB : JetBound g x N B) :
    JetBound (fun y => f y * g y) x N ((2 : ℝ) ^ N * A * B) := by
  intro w hw
  have hA : 0 ≤ A := hfA.nonneg
  have hB : 0 ≤ B := hgB.nonneg
  have hfj : ∀ v, v.Sublist w → ‖complexIndependentJet v f x‖ ≤ A := by
    intro v hv
    exact hfA v ((List.Sublist.length_le hv).trans hw)
  have hgj : ∀ v, v.Sublist w → ‖complexIndependentJet v g x‖ ≤ B := by
    intro v hv
    exact hgB v ((List.Sublist.length_le hv).trans hw)
  calc
    ‖complexIndependentJet w (fun y => f y * g y) x‖ ≤
        (2 : ℝ) ^ w.length * A * B :=
      norm_independentJet_mul_le hU hf hg w hx hA hB hfj hgj
    _ = ((2 : ℝ) ^ w.length) * (A * B) := by ring
    _ ≤ ((2 : ℝ) ^ N) * (A * B) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hw)
        (mul_nonneg hA hB)
    _ = (2 : ℝ) ^ N * A * B := by ring

/-- Constant multiples of a jet-bounded smooth function. -/
private theorem jetBound_const_mul_on {d : ℕ} {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : ComplexSpace d} (hx : x ∈ U) (c : ℂ)
    {N : ℕ} {A : ℝ} (hfA : JetBound f x N A) :
    JetBound (fun y => c * f y) x N (‖c‖ * A) := by
  intro w hw
  rw [complexIndependentJet_const_mul_on hU hf c w hx]
  calc
    ‖c * complexIndependentJet w f x‖ =
        ‖c‖ * ‖complexIndependentJet w f x‖ := norm_mul _ _
    _ ≤ ‖c‖ * A := mul_le_mul_of_nonneg_left (hfA w hw) (norm_nonneg c)

/-- Every independent jet of the zero function vanishes. -/
private theorem complexIndependentJet_zero {d : ℕ} (w : List (ComplexDerivativeSlot d)) :
    complexIndependentJet w (fun _ : ComplexSpace d => (0 : ℂ)) = 0 := by
  induction w with
  | nil => rfl
  | cons slot rest ih =>
    funext x
    change fderiv ℝ (complexIndependentJet rest (fun _ : ComplexSpace d => (0 : ℂ))) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = 0
    rw [ih]
    change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = 0
    rw [fderiv_const_apply]
    rfl

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}

/-- The own scale has positive real part on the fringe of its band. -/
private theorem fringe_scale_re_pos (a : ι) (sign : Bool) {z : ℂ}
    (hz : z ∈ bandFringe A E a sign i) :
    0 < (((A.test a).geometry.determination sign i).scale i z).re := by
  have hzdom : z ∈ ((A.test a).geometry.room sign i).domain := hz.1.1
  have hstart : ((A.test a).geometry.room sign i).start < z.re := hzdom.1
  have href : 1 < (A.test a).path.referenceLog i z.re :=
    (A.test a).geometry.reference_positive sign i i z.re hstart
  have hbase : 0 < 1 + (A.test a).path.referenceLog i z.re :=
    add_pos zero_lt_one (lt_trans zero_lt_one href)
  have hnum : 0 < (A.test a).path.scale i z.re := by
    rw [FreePath.scale]
    exact Real.exp_pos _
  exact (div_pos hnum (pow_pos hbase _)).trans_le
    ((A.test a).geometry.retained_buffer sign i i z le_rfl hzdom)

private theorem fringeBound_congr (N : ℕ)
    {f g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ} {κ : ℝ}
    (hfg : ∀ a sign z, f a sign z = g a sign z) (hf : FringeBound A E i f N κ) :
    FringeBound A E i g N κ := by
  rcases hf with ⟨K, H, hH, hB⟩
  refine ⟨K, H, hH, ?_⟩
  intro a sign z hz hready
  rw [← hfg a sign z]
  exact hB a sign z hz hready

private theorem fringeSmooth_congr
    {f g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    (hfg : ∀ a sign z, f a sign z = g a sign z) (hf : FringeSmooth A E i f) :
    FringeSmooth A E i g := by
  intro a sign z hz
  obtain ⟨U, hU, hx, hC⟩ := hf a sign z hz
  exact ⟨U, hU, hx, hfg a sign z ▸ hC⟩

private theorem fringeBound_product (N : ℕ)
    {f g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ} {κ₁ κ₂ : ℝ}
    (hf : FringeBound A E i f N κ₁) (hg : FringeBound A E i g N κ₂)
    (hsf : FringeSmooth A E i f) (hsg : FringeSmooth A E i g) :
    FringeBound A E i (fun a sign z y => f a sign z y * g a sign z y) N (κ₁ + κ₂) := by
  rcases hf with ⟨K₁, H₁, hH₁, hfB⟩
  rcases hg with ⟨K₂, H₂, hH₂, hgB⟩
  refine ⟨(2 : ℝ) ^ N * K₁ * K₂, ⟨H₁.comparisons ++ H₂.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH₁ e he
    · exact hH₂ e he
  · intro a sign z hz hready
    have hready1 : H₁.Ready (A.test a).path z.re :=
      fun e he => hready e (List.mem_append_left H₂.comparisons he)
    have hready2 : H₂.Ready (A.test a).path z.re :=
      fun e he => hready e (List.mem_append_right H₁.comparisons he)
    obtain ⟨U₁, hU₁, hx₁, hfU⟩ := hsf a sign z hz
    obtain ⟨U₂, hU₂, hx₂, hgU⟩ := hsg a sign z hz
    have hU : IsOpen (U₁ ∩ U₂) := hU₁.inter hU₂
    have hx : (A.test a).input z ∈ U₁ ∩ U₂ := ⟨hx₁, hx₂⟩
    have hfC := hfU.mono (Set.inter_subset_left (s := U₁) (t := U₂))
    have hgC := hgU.mono (Set.inter_subset_right (s := U₁) (t := U₂))
    have hmul := jetBound_mul_on hU hfC hgC hx (hfB a sign z hz hready1) (hgB a sign z hz hready2)
    set r : ℝ := (((A.test a).geometry.determination sign i).scale i z).re
    have hexp : Real.exp (κ₁ * r) * Real.exp (κ₂ * r) = Real.exp ((κ₁ + κ₂) * r) := by
      rw [← Real.exp_add, show κ₁ * r + κ₂ * r = (κ₁ + κ₂) * r by ring]
    have heq :
        (2 : ℝ) ^ N * (K₁ * Real.exp (κ₁ * r)) * (K₂ * Real.exp (κ₂ * r)) =
          (2 : ℝ) ^ N * K₁ * K₂ * Real.exp ((κ₁ + κ₂) * r) := by
      calc
        (2 : ℝ) ^ N * (K₁ * Real.exp (κ₁ * r)) * (K₂ * Real.exp (κ₂ * r)) =
            (2 : ℝ) ^ N * K₁ * K₂ * (Real.exp (κ₁ * r) * Real.exp (κ₂ * r)) := by ring
        _ = (2 : ℝ) ^ N * K₁ * K₂ * Real.exp ((κ₁ + κ₂) * r) := by rw [hexp]
    rw [heq] at hmul
    exact hmul

private theorem fringeBound_sum (N : ℕ)
    {f g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ} {κ : ℝ}
    (hf : FringeBound A E i f N κ) (hg : FringeBound A E i g N κ)
    (hsf : FringeSmooth A E i f) (hsg : FringeSmooth A E i g) :
    FringeBound A E i (fun a sign z y => f a sign z y + g a sign z y) N κ := by
  rcases hf with ⟨K₁, H₁, hH₁, hfB⟩
  rcases hg with ⟨K₂, H₂, hH₂, hgB⟩
  refine ⟨K₁ + K₂, ⟨H₁.comparisons ++ H₂.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH₁ e he
    · exact hH₂ e he
  · intro a sign z hz hready
    have hready1 : H₁.Ready (A.test a).path z.re :=
      fun e he => hready e (List.mem_append_left H₂.comparisons he)
    have hready2 : H₂.Ready (A.test a).path z.re :=
      fun e he => hready e (List.mem_append_right H₁.comparisons he)
    obtain ⟨U₁, hU₁, hx₁, hfU⟩ := hsf a sign z hz
    obtain ⟨U₂, hU₂, hx₂, hgU⟩ := hsg a sign z hz
    have hU : IsOpen (U₁ ∩ U₂) := hU₁.inter hU₂
    have hx : (A.test a).input z ∈ U₁ ∩ U₂ := ⟨hx₁, hx₂⟩
    have hadd := jetBound_add_on hU
      (hfU.mono (Set.inter_subset_left (s := U₁) (t := U₂)))
      (hgU.mono (Set.inter_subset_right (s := U₁) (t := U₂))) hx
      (hfB a sign z hz hready1) (hgB a sign z hz hready2)
    set r : ℝ := (((A.test a).geometry.determination sign i).scale i z).re
    have heq : K₁ * Real.exp (κ * r) + K₂ * Real.exp (κ * r) =
        (K₁ + K₂) * Real.exp (κ * r) := by rw [← add_mul]
    rw [heq] at hadd
    exact hadd

private theorem fringeBound_cmul (N : ℕ)
    {f : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ} (c : ℂ) {κ : ℝ}
    (hf : FringeBound A E i f N κ) (hs : FringeSmooth A E i f) :
    FringeBound A E i (fun a sign z y => c * f a sign z y) N κ := by
  rcases hf with ⟨K, H, hH, hB⟩
  refine ⟨‖c‖ * K, H, hH, ?_⟩
  intro a sign z hz hready
  obtain ⟨U, hU, hx, hfU⟩ := hs a sign z hz
  have hcm := jetBound_const_mul_on hU hfU hx c (hB a sign z hz hready)
  set r : ℝ := (((A.test a).geometry.determination sign i).scale i z).re
  have heq : ‖c‖ * (K * Real.exp (κ * r)) = (‖c‖ * K) * Real.exp (κ * r) := by
    rw [mul_assoc]
  rw [heq] at hcm
  exact hcm

private theorem fringeSmooth_const_mul
    {f : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ} (c : ℂ) (hf : FringeSmooth A E i f) :
    FringeSmooth A E i (fun a sign z y => c * f a sign z y) := by
  intro a sign z hz
  obtain ⟨U, hU, hx, hfU⟩ := hf a sign z hz
  exact ⟨U, hU, hx, contDiffOn_const.mul hfU⟩

private theorem fringeSmooth_add
    {f g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    (hf : FringeSmooth A E i f) (hg : FringeSmooth A E i g) :
    FringeSmooth A E i (fun a sign z y => f a sign z y + g a sign z y) := by
  intro a sign z hz
  obtain ⟨U, hU, hx, hfU⟩ := hf a sign z hz
  obtain ⟨V, hV, hv, hgV⟩ := hg a sign z hz
  exact ⟨U ∩ V, hU.inter hV, ⟨hx, hv⟩,
    (hfU.mono (Set.inter_subset_left (s := U) (t := V))).add
      (hgV.mono (Set.inter_subset_right (s := U) (t := V)))⟩

private theorem fringeBound_mono (N : ℕ)
    {f : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ} {κ κ' : ℝ}
    (hκ : κ ≤ κ') (hf : FringeBound A E i f N κ) : FringeBound A E i f N κ' := by
  rcases hf with ⟨K, H, hH, hB⟩
  refine ⟨|K|, H, hH, ?_⟩
  intro a sign z hz hready
  have hpos := fringe_scale_re_pos a sign hz
  refine (hB a sign z hz hready).mono ?_
  set r : ℝ := (((A.test a).geometry.determination sign i).scale i z).re
  have hr : 0 ≤ r := hpos.le
  calc
    K * Real.exp (κ * r) ≤ |K| * Real.exp (κ * r) :=
      mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_nonneg _)
    _ ≤ |K| * Real.exp (κ' * r) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ hr)) (abs_nonneg K)

private theorem fringeBound_zero (N : ℕ) (κ : ℝ) :
    FringeBound A E i (fun _ _ _ _ => (0 : ℂ)) N κ := by
  refine ⟨0, ⟨[]⟩, ?_, ?_⟩
  · intro _e he
    cases he
  · intro a sign z _hz _hready
    unfold JetBound
    intro w _hw
    rw [congrFun (complexIndependentJet_zero w) ((A.test a).input z)]
    simp only [Pi.zero_apply, norm_zero, zero_mul]
    exact le_refl (0 : ℝ)

private theorem fringeSmooth_zero : FringeSmooth A E i (fun _ _ _ _ => (0 : ℂ)) := by
  intro _a _sign _z _hz
  exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, contDiffOn_const⟩

private theorem fringeBound_list_aux (N : ℕ) (L : List (Fin m)) (c : Fin m → ℂ)
    (f : Fin m → ι → Bool → ℂ → ComplexSpace (n + k) → ℂ) {κ : ℝ}
    (hL : ∀ q ∈ L, FringeBound A E i (f q) N κ ∧ FringeSmooth A E i (f q)) :
    FringeBound A E i (fun a sign z y => (L.map fun q => c q * f q a sign z y).sum) N κ ∧
      FringeSmooth A E i (fun a sign z y => (L.map fun q => c q * f q a sign z y).sum) := by
  induction L with
  | nil =>
    exact ⟨fringeBound_congr N
        (fun a sign z => by funext y; simp [List.map_nil, List.sum_nil]) (fringeBound_zero N κ),
      fringeSmooth_congr (fun a sign z => by funext y; simp [List.map_nil, List.sum_nil])
        fringeSmooth_zero⟩
  | cons q L ih =>
    have hq := hL q List.mem_cons_self
    have htail := ih (fun q' hmem => hL q' (List.mem_cons_of_mem q hmem))
    rcases hq with ⟨hqB, hqS⟩
    rcases htail with ⟨htB, htS⟩
    have hheadB := fringeBound_cmul N (c q) hqB hqS
    have hheadS := fringeSmooth_const_mul (c q) hqS
    have hsumB := fringeBound_sum N hheadB htB hheadS htS
    have hsumS := fringeSmooth_add hheadS htS
    exact ⟨fringeBound_congr N
        (fun a sign z => by funext y; simp [List.map_cons, List.sum_cons]) hsumB,
      fringeSmooth_congr (fun a sign z => by funext y; simp [List.map_cons, List.sum_cons])
        hsumS⟩

private theorem fringeBound_list (N : ℕ) (L : List (Fin m)) (c : Fin m → ℂ)
    (f : Fin m → ι → Bool → ℂ → ComplexSpace (n + k) → ℂ) {κ : ℝ}
    (hL : ∀ q ∈ L, FringeBound A E i (f q) N κ ∧ FringeSmooth A E i (f q)) :
    FringeBound A E i (fun a sign z y => (L.map fun q => c q * f q a sign z y).sum) N κ :=
  (fringeBound_list_aux N L c f hL).1

private theorem fringeBound_germ (N : ℕ)
    {f f' : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ} {κ : ℝ}
    (hf : FringeBound A E i f N κ)
    (hagree : ∀ a sign z, z ∈ bandFringe A E a sign i →
      f' a sign z =ᶠ[nhds ((A.test a).input z)] f a sign z) :
    FringeBound A E i f' N κ := by
  rcases hf with ⟨K, H, hH, hB⟩
  refine ⟨K, H, hH, ?_⟩
  intro a sign z hz hready
  unfold JetBound
  intro w hw
  have hjet :=
    (Hilbert16.Blueprint.complexIndependentJet_eventuallyEq (hagree a sign z hz) w).self_of_nhds
  rw [hjet]
  exact hB a sign z hz hready w hw

/- Proof sketch. Each part concatenates thresholds (provenance by cases) and uses the jet algebra at one point:
products `jetBound_mul` on the intersection of the two open sets (`2^N K₁ K₂`, exponents add:
`Real.exp_add`); sums `jetBound_add`; constant multiples `jetBound_const_mul`; monotonicity in the
exponent needs `Re Z ≥ 0` (add `displayedGrowthThreshold A`; `displayedGrowth_point` with
`BandRoom.fringe_subset_belowSide`) and `|K|`; finite sums by induction on the list (empty sum:
`K = 0`); germ congruence by `complexIndependentJet_congr` on an open neighbourhood where the
functions agree.
Tools: `Re Z_{i,i} ≥ 1` at ready fringe points from `displayedGrowth_point A a
(BandRoom.fringe_subset_belowSide _ hz) hr` with `displayedGrowthThreshold A`
(ExponentialMonomial/DisplayedFamilyGrowth.lean; provenance
`displayedGrowthThreshold_expressions`); thresholds are concatenations of comparison
lists; jet algebra `jetBound_add`, `jetBound_mul`, `jetBound_exp`, `jetBound_const_mul`
(ExponentialMonomial/Pending/JetBound*.lean), `JetBound.mono/of_le`; germ equality of jets
`complexIndependentJet_congr` (ImplicitRoots/Defects.lean) and `representative_jet_eq`
(PacketCalculus/LiftedEvaluation.lean); representatives of sums and products are
`AddRep`s (`liftedAdd`, PacketCalculus/ArithmeticCore.lean; `liftedMul`,
OwningSymbols/LiftedConstants.lean); jets of `W^a` with any loss `δ > 0`:
`transitionWeightJet_family_small_loss` (PacketCalculus/Pending/PolySourceAlgebra.lean),
after identifying `bandWeight` jets with `transitionWeightJet` (ExponentialMonomial/
MonomialEstimates.lean) through `representative_jet_eq` on the band logarithm (both
read `C.logarithm sign i i` at the lift of band `i`, `(E a).logarithm_lift`); a coefficient
outside the support vanishes on its domains (`TailSeries.absent_value`). -/
/-- Fringe bounds are closed under products (exponents add), sums, constant multiples, larger
exponents, finite sums of constant multiples and germ equality. -/
theorem fringeBound_closure (N : ℕ) :
    (∀ {f g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ} {κ₁ κ₂ : ℝ}, FringeBound A E i f N κ₁ → FringeBound A E i g N κ₂ →
      FringeSmooth A E i f → FringeSmooth A E i g →
      FringeBound A E i (fun a sign z y => f a sign z y * g a sign z y) N (κ₁ + κ₂)) ∧
    (∀ {f g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ} {κ : ℝ}, FringeBound A E i f N κ → FringeBound A E i g N κ →
      FringeSmooth A E i f → FringeSmooth A E i g →
      FringeBound A E i (fun a sign z y => f a sign z y + g a sign z y) N κ) ∧
    (∀ {f : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ} (c : ℂ) {κ : ℝ}, FringeBound A E i f N κ → FringeSmooth A E i f →
      FringeBound A E i (fun a sign z y => c * f a sign z y) N κ) ∧
    (∀ {f : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ} {κ κ' : ℝ}, κ ≤ κ' → FringeBound A E i f N κ → FringeBound A E i f N κ') ∧
    (∀ (L : List (Fin m)) (c : Fin m → ℂ) (f : Fin m → ι → Bool → ℂ → ComplexSpace (n + k) → ℂ) {κ : ℝ},
      (∀ q ∈ L, FringeBound A E i (f q) N κ ∧ FringeSmooth A E i (f q)) →
      FringeBound A E i (fun a sign z y => (L.map fun q => c q * f q a sign z y).sum) N κ) ∧
    (∀ {f f' : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ} {κ : ℝ}, FringeBound A E i f N κ →
      (∀ a sign z, z ∈ bandFringe A E a sign i →
        f' a sign z =ᶠ[nhds ((A.test a).input z)] f a sign z) →
      FringeBound A E i f' N κ) :=
  ⟨fringeBound_product N, fringeBound_sum N, fringeBound_cmul N, fringeBound_mono N,
    fringeBound_list N, fringeBound_germ N⟩

end Hilbert16.OwningSymbols
