import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.OrdinaryProducers.SectionBackgroundTransition
/-! # The derivatives of the normalizations of a frame

The scales of a band are the free inputs and the exponentials of the triangular rows. So all derivatives of a normalization
are bounded by the exponential of a fixed multiple of the real parts and the logarithmic sizes of the retained scales, when the
derivatives of the retained backgrounds are bounded. The multiple depends on the flag, the number of derivatives and the bounds
alone.
Source: `02-flags.tex:17–49`; `03-separation.tex:187–204`; `04-calculus.tex:95–109,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open scoped Topology

/-! ### Exponentials of tame functions -/

/-- The derivatives of an exponential have the order of its value. Source: `04-calculus.tex:291–306,337–354`. -/
theorem JetOrder.exp_tame {I : Type*} {d : ℕ} {H : Filter I} {Λ : I → ℝ} {X : I → ComplexSpace d} (large : Tendsto Λ H atTop)
    {Z : I → ComplexSpace d → ℂ} {N : ℕ} {a : ℝ} (tame : JetOrder H Λ X N 0 Z)
    (value : JetOrder H Λ X 0 a fun i y => Complex.exp (Z i y)) : JetOrder H Λ X N a fun i y => Complex.exp (Z i y) := by
  induction N with
  | zero => exact value
  | succ N ih =>
    refine .step value fun s => ?_
    have part := (tame.slot s).mul large (ih tame.weaken)
    rw [zero_add] at part
    refine part.congr ?_
    filter_upwards [tame.smooth] with i hi
    exact (slotD_exp hi s).symm

/-- A coordinate has the order of its value. -/
theorem JetOrder.input_coordinate {I : Type*} {d : ℕ} {H : Filter I} {Λ : I → ℝ} {X : I → ComplexSpace d} (large : Tendsto Λ H atTop)
    (N : ℕ) (c : Fin d) (value : ∀ M' < (0 : ℝ), ∀ᶠ i in H, ‖X i c‖ ≤ Real.exp (-M' * Λ i)) :
    JetOrder H Λ X N 0 fun _ y => y c := by
  have smooth (x : ComplexSpace d) : SmoothAt (fun y : ComplexSpace d => y c) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) c).contDiff).contDiffAt
  have base : JetOrder H Λ X 0 0 fun (_ : I) (y : ComplexSpace d) => y c :=
    .base (Eventually.of_forall fun _ => smooth _) value
  cases N with
  | zero => exact base
  | succ N =>
    refine .step base fun s => ?_
    have const : (fun (_ : I) => slotD s fun y : ComplexSpace d => y c) =
        fun _ _ => (Pi.single s.1 (if s.2 then Complex.I else 1) : ComplexSpace d) c := by
      funext _ y
      exact congrArg (fun D : ComplexSpace d →L[ℝ] ℂ => D (Pi.single s.1 (if s.2 then Complex.I else 1)))
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) c).fderiv
    rw [const]
    exact JetOrder.bounded large N (C := ‖(Pi.single s.1 (if s.2 then Complex.I else 1) : ComplexSpace d) c‖)
      (Eventually.of_forall fun _ => le_rfl)

/-! ### Scales near one input -/

variable {m n k : ℕ}

/-- The scales of a band near one input, with bounded backgrounds and one bound of their sizes, and the exponents of a
normalization. Source: `02-flags.tex:17–49`; `04-calculus.tex:95–109`. -/
structure ScaleGerm (F : FlagSignature m k) (n : ℕ) (j : Fin m) (N : ℕ) (M : ℝ) where
  point : ComplexSpace (n + k)
  scale : Fin m → ComplexSpace (n + k) → ℂ
  background : Fin m → ComplexSpace (n + k) → ℂ
  exponent : Fin m → ℝ
  size : ℝ
  smooth : ∀ i, j ≤ i → SmoothAt (scale i) point
  background_smooth : ∀ i, j ≤ i → SmoothAt (background i) point
  free : ∀ l, j ≤ F.freeNode l → scale (F.freeNode l) =ᶠ[𝓝 point] fun y => y (Fin.natAdd n l)
  row : ∀ i, j ≤ i → i ∉ range F.freeNode →
    scale i =ᶠ[𝓝 point] fun y => Complex.exp (∑ l, (F.coefficient i l : ℂ) * scale l y + background i y)
  bounded : ∀ i, j ≤ i → ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → ‖complexIndependentJet w (background i) point‖ ≤ M
  earlier : ∀ i, i < j → exponent i = 0
  exponent_le : ∀ i, |exponent i| ≤ M
  size_nonneg : 0 ≤ size
  re_le : ∀ i, j ≤ i → |(scale i point).re| ≤ size
  norm_le : ∀ i, j ≤ i → ‖scale i point‖ ≤ Real.exp size

/-- One multiple bounds the derivatives of the normalizations at all germs. Source: `04-calculus.tex:95–109,407–429`. -/
theorem exists_germ_growth (F : FlagSignature m k) (n : ℕ) (j : Fin m) (N : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ScaleGerm F n j N M, ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
      ‖complexIndependentJet w (fun y => Complex.exp (∑ i, (g.exponent i : ℂ) * g.scale i y)) g.point‖ ≤
        Real.exp (C * (g.size + 1)) := by
  classical
  let I := ScaleGerm F n j N M × ℝ
  let H : Filter I := comap Prod.snd atTop
  let Λ : I → ℝ := fun i => i.2 * (i.1.size + 1)
  have late (c : ℝ) : ∀ᶠ i in H, c ≤ i.2 := tendsto_comap.eventually (eventually_ge_atTop c)
  have large : Tendsto Λ H atTop := tendsto_atTop.mpr fun T => by
    filter_upwards [late (max T 0)] with i hi
    have p0 : 0 ≤ i.2 := (le_max_right _ _).trans hi
    change T ≤ i.2 * (i.1.size + 1)
    nlinarith [i.1.size_nonneg, (le_max_left T 0).trans hi]
  -- a fixed multiple of the size is small against the scale
  have small (C : ℝ) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ i in H, C * i.1.size ≤ ε * Λ i := by
    filter_upwards [late (max C 0 / ε)] with i hi
    have s0 := i.1.size_nonneg
    have : max C 0 ≤ ε * i.2 := by
      rw [div_le_iff₀ pos] at hi
      linarith
    calc C * i.1.size ≤ (ε * i.2) * i.1.size := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans this) s0
      _ ≤ (ε * i.2) * (i.1.size + 1) := mul_le_mul_of_nonneg_left (by linarith) ((le_max_right _ _).trans this)
      _ = ε * Λ i := by ring
  let X : I → ComplexSpace (n + k) := fun i => i.1.point
  have back (i : Fin m) (hi : j ≤ i) : JetOrder H Λ X N 0 fun g => g.1.background i := by
    refine ⟨Eventually.of_forall fun g => g.1.background_smooth i hi, fun w hw L hL => ?_⟩
    filter_upwards [absorb large M hL] with g hg
    refine (g.1.bounded i hi w hw).trans (le_trans ?_ hg)
    simp
  have sized (i : Fin m) (hi : j ≤ i) : JetOrder H Λ X 0 0 fun g => g.1.scale i := by
    refine .base (Eventually.of_forall fun g => g.1.smooth i hi) fun L hL => ?_
    filter_upwards [small 1 (neg_pos.mpr hL)] with g hg
    exact (g.1.norm_le i hi).trans (Real.exp_le_exp.mpr (by linarith))
  have scales : ∀ q : ℕ, ∀ i : Fin m, m - i.val ≤ q → j ≤ i → JetOrder H Λ X N 0 fun g => g.1.scale i := by
    intro q
    induction q with
    | zero => exact fun i h => absurd i.isLt (by omega)
    | succ q ih =>
      intro i hq hi
      by_cases free : i ∈ range F.freeNode
      · obtain ⟨l, rfl⟩ := free
        refine (JetOrder.input_coordinate large N (Fin.natAdd n l) fun L hL => ?_).congr
          (Eventually.of_forall fun g => (g.1.free l hi).symm)
        filter_upwards [(sized _ hi).value L hL] with g hg
        rwa [(g.1.free l hi).eq_of_nhds] at hg
      · have rowTame : JetOrder H Λ X N 0 (fun (g : I) y => ∑ l, (F.coefficient i l : ℂ) * g.1.scale l y + g.1.background i y) := by
          have sum : JetOrder H Λ X N 0 (∑ l, fun (g : I) y => (F.coefficient i l : ℂ) * g.1.scale l y) := by
            refine JetOrder.sum large _ fun l _ => ?_
            rcases le_or_gt l i with h | h
            · refine (JetOrder.zero N 0).congr (Eventually.of_forall fun g => Eventually.of_forall fun y => ?_)
              change 0 = (F.coefficient i l : ℂ) * g.1.scale l y
              rw [F.triangular i l h, Complex.ofReal_zero, zero_mul]
            · exact (ih l (by have := Fin.lt_def.mp h; have := l.isLt; omega) (hi.trans h.le)).smul large _
          refine (sum.add large (back i hi)).congr (Eventually.of_forall fun g => Eventually.of_forall fun y => ?_)
          simp only [Pi.add_apply, Finset.sum_apply]
        refine (JetOrder.exp_tame large rowTame ?_).congr (Eventually.of_forall fun g => (g.1.row i hi free).symm)
        exact (sized i hi).congr (Eventually.of_forall fun g => g.1.row i hi free)
  have all (i : Fin m) (hi : j ≤ i) := scales m i (Nat.sub_le _ _) hi
  have form : JetOrder H Λ X N 0 (fun (g : I) y => ∑ i, (g.1.exponent i : ℂ) * g.1.scale i y) := by
    have sum : JetOrder H Λ X N 0 (∑ i, fun (g : I) y => (g.1.exponent i : ℂ) * g.1.scale i y) := by
      refine JetOrder.sum large _ fun i _ => ?_
      rcases lt_or_ge i j with h | h
      · refine (JetOrder.zero N 0).congr (Eventually.of_forall fun g => Eventually.of_forall fun y => ?_)
        change 0 = (g.1.exponent i : ℂ) * g.1.scale i y
        rw [g.1.earlier i h, Complex.ofReal_zero, zero_mul]
      · have := (JetOrder.bounded (X := X) large N (c := fun g : I => (g.1.exponent i : ℂ)) (C := M) (Eventually.of_forall fun g => by
          rw [Complex.norm_real]
          exact g.1.exponent_le i)).mul large (all i h)
        rwa [zero_add] at this
    refine sum.congr (Eventually.of_forall fun g => Eventually.of_forall fun y => ?_)
    simp only [Finset.sum_apply]
  have value : JetOrder H Λ X 0 0 (fun (g : I) y => Complex.exp (∑ i, (g.1.exponent i : ℂ) * g.1.scale i y)) := by
    refine .base (form.smooth.mono fun g hg => hg.cexp) fun L hL => ?_
    filter_upwards [small (m * M) (neg_pos.mpr hL)] with g hg
    rw [Complex.norm_exp, Complex.re_sum]
    refine Real.exp_le_exp.mpr (le_trans ?_ (hg.trans_eq (by ring)))
    refine (Finset.sum_le_sum fun i _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] : ∑ _i : Fin m, M * g.1.size = _)
    rw [Complex.re_ofReal_mul]
    have M0 : 0 ≤ M := (abs_nonneg _).trans (g.1.exponent_le i)
    rcases lt_or_ge i j with h | h
    · rw [g.1.earlier i h, zero_mul]
      exact mul_nonneg M0 g.1.size_nonneg
    · exact (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul (g.1.exponent_le i) (g.1.re_le i h) (abs_nonneg _) M0))
  have done := JetOrder.exp_tame large form value
  have words : {w : List (ComplexDerivativeSlot (n + k)) | w.length ≤ N}.Finite := List.finite_length_le _ _
  have bound := (words.eventually_all.mpr fun w hw => done.word w hw (-1) (by norm_num)).and (late 0)
  obtain ⟨s, hs, sub⟩ := mem_comap.mp bound
  obtain ⟨c, hc⟩ := mem_atTop_sets.mp hs
  refine ⟨max c 0, le_max_right _ _, fun g w hw => ?_⟩
  have := (sub (show ((g, max c 0) : I) ∈ Prod.snd ⁻¹' s from hc _ (le_max_left _ _))).1 w hw
  simpa only [neg_neg, one_mul] using this

/-! ### Normalizations of an evaluation -/

/-- The derivatives of an evaluation are those of any representative at its determination. -/
theorem evaluation_jet {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d} {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (e : LiftedEvaluation g D input) {z : ℂ} (hz : z ∈ D) (r : RepresentativeAt g e.lift (input z))
    (w : List (ComplexDerivativeSlot d)) : e.jet w z = complexIndependentJet w (g.value r.representative) (input z) := by
  obtain ⟨W, r', _, zW, tag, read⟩ := e.locally_represented z hz
  obtain ⟨dom, jet⟩ := read z ⟨zW, hz⟩
  rw [jet w]
  refine (jet_congr ?_ w).eq_of_nhds
  filter_upwards [((g.domain_open r').inter (g.domain_open r.representative)).mem_nhds ⟨dom, r.contains⟩] with y hy
  exact g.overlap r' r.representative (tag.trans r.same_lift.symm) hy

theorem exists_representative {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d} {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (e : LiftedEvaluation g D input) {z : ℂ} (hz : z ∈ D) : Nonempty (RepresentativeAt g e.lift (input z)) := by
  obtain ⟨W, r, _, zW, tag, read⟩ := e.locally_represented z hz
  exact ⟨⟨r, (read z ⟨zW, hz⟩).1, tag⟩⟩

variable {Tag : Type} {F : FlagSignature m k} {b : Space n}

/-- The derivatives of the normalizations of a band are bounded by the exponential of a fixed multiple of the sizes of its
retained scales, for all cores and all tests with bounded derivatives of the retained backgrounds.
Source: `03-separation.tex:187–204`; `04-calculus.tex:95–109,407–429`. -/
theorem exists_normalization_growth (F : FlagSignature m k) (n N : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : Space n} (K : PacketCore Tag F n b) {R : PacketRequest m n k b} (T : PacketTest F n b R)
      (E : PacketEvaluation K T) (sign : Bool) (r : NormalizationRequest m) {D : Set ℂ}
      (V : FormulaEvaluation E (Hilbert16.Blueprint.PacketFormula.normalization sign r.band r.exponent) D) (z : ℂ), z ∈ D →
      z ∈ (T.geometry.room sign r.band).domain → (∀ i, |r.exponent i| ≤ M) →
      (∀ i, r.band ≤ i → ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → ‖(E.background sign r.band i).jet w z‖ ≤ M) →
      ∀ s : ℝ, 0 ≤ s → (∀ i, r.band ≤ i → |((T.geometry.determination sign r.band).scale i z).re| +
        logPlusNorm ((T.geometry.determination sign r.band).scale i z) ≤ s) →
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → logPlusNorm (V.jet w z) ≤ C * (s + 1) := by
  choose C C0 growth using fun j : Fin m => exists_germ_growth F n j N M
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ => C0 j, fun {b} K {R} T E sign r {D} V z hz room exponents backs s s0 scales w hw => ?_⟩
  let x := T.input z
  have logs (i : Fin m) : Nonempty (RepresentativeAt (K.logarithm sign r.band i) (E.lift sign r.band) x) := by
    have := exists_representative (E.logarithm sign r.band i) room
    rwa [E.logarithm_lift] at this
  have grounds (i : Fin m) : Nonempty (RepresentativeAt (K.background sign r.band i) (E.lift sign r.band) x) := by
    have := exists_representative (E.background sign r.band i) room
    rwa [E.background_lift] at this
  let L i := (logs i).some
  let B i := (grounds i).some
  have smoothL (i : Fin m) : SmoothAt ((K.logarithm sign r.band i).value (L i).representative) x :=
    ((K.logarithm sign r.band i).smooth _).contDiffAt (((K.logarithm sign r.band i).domain_open _).mem_nhds (L i).contains)
  have smoothB (i : Fin m) : SmoothAt ((K.background sign r.band i).value (B i).representative) x :=
    ((K.background sign r.band i).smooth _).contDiffAt (((K.background sign r.band i).domain_open _).mem_nhds (B i).contains)
  have near : ∀ᶠ y in 𝓝 x, (∀ i, y ∈ (K.logarithm sign r.band i).domain (L i).representative) ∧
      ∀ i, y ∈ (K.background sign r.band i).domain (B i).representative :=
    (eventually_all.mpr fun i => ((K.logarithm sign r.band i).domain_open _).mem_nhds (L i).contains).and
      (eventually_all.mpr fun i => ((K.background sign r.band i).domain_open _).mem_nhds (B i).contains)
  have identity : ∀ᶠ y in 𝓝 x, (∀ l, Complex.exp ((K.logarithm sign r.band (F.freeNode l)).value (L (F.freeNode l)).representative y) =
      y (Fin.natAdd n l)) ∧ ∀ i, i ∉ range F.freeNode → (K.logarithm sign r.band i).value (L i).representative y =
        ∑ l, (F.coefficient i l : ℂ) * Complex.exp ((K.logarithm sign r.band l).value (L l).representative y) +
          (K.background sign r.band i).value (B i).representative y := by
    filter_upwards [near] with y hy
    exact K.flag_identity sign r.band (E.lift sign r.band) y (fun i => ⟨_, hy.1 i, (L i).same_lift⟩) fun i => ⟨_, hy.2 i, (B i).same_lift⟩
  have value (i : Fin m) : Complex.exp ((K.logarithm sign r.band i).value (L i).representative x) =
      (T.geometry.determination sign r.band).scale i z := by
    unfold BandDetermination.scale
    rw [← E.logarithm_identity sign r.band i z room]
    have h := evaluation_jet (E.logarithm sign r.band i) room ⟨(L i).representative, (L i).contains,
      (L i).same_lift.trans (E.logarithm_lift sign r.band i).symm⟩ []
    exact congrArg Complex.exp h.symm
  have pos (y : ℂ) : 0 ≤ logPlusNorm y := Real.log_nonneg (le_max_left _ _)
  let g : ScaleGerm F n r.band N M :=
    { point := x
      scale := fun i y => Complex.exp ((K.logarithm sign r.band i).value (L i).representative y)
      background := fun i => (K.background sign r.band i).value (B i).representative
      exponent := r.exponent
      size := s
      smooth := fun i _ => (smoothL i).cexp
      background_smooth := fun i _ => smoothB i
      free := fun l _ => identity.mono fun y hy => hy.1 l
      row := fun i _ hi => identity.mono fun y hy => congrArg Complex.exp (hy.2 i hi)
      bounded := fun i hi w hw => by
        have h := evaluation_jet (E.background sign r.band i) room ⟨(B i).representative, (B i).contains,
          (B i).same_lift.trans (E.background_lift sign r.band i).symm⟩ w
        rw [← h]
        exact backs i hi w hw
      earlier := r.no_earlier
      exponent_le := exponents
      size_nonneg := s0
      re_le := fun i hi => by
        rw [value]
        linarith [scales i hi, pos ((T.geometry.determination sign r.band).scale i z)]
      norm_le := fun i hi => by
        rw [value]
        have p : (0 : ℝ) < max 1 ‖(T.geometry.determination sign r.band).scale i z‖ := zero_lt_one.trans_le (le_max_left _ _)
        refine (le_max_right 1 _).trans ((Real.log_le_iff_le_exp p).mp ?_)
        exact (le_add_of_nonneg_left (abs_nonneg _)).trans (scales i hi) }
  have bound := growth r.band g w hw
  obtain ⟨W, v, openW, xW, atoms, _, jet⟩ := V.local_formula z hz
  have same : (Hilbert16.Blueprint.PacketFormula.normalization sign r.band r.exponent).eval v =ᶠ[𝓝 x]
      fun y => Complex.exp (∑ i, (r.exponent i : ℂ) * Complex.exp ((K.logarithm sign r.band i).value (L i).representative y)) := by
    filter_upwards [openW.mem_nhds xW, near] with y yW hy
    rw [Hilbert16.OrdinaryProducers.normalization_eval]
    refine congrArg Complex.exp (Finset.sum_congr rfl fun i _ => congrArg (fun t => (r.exponent i : ℂ) * Complex.exp t) ?_)
    obtain ⟨a, tag, dom, eq⟩ := atoms (.logarithm sign r.band i)
      ((Hilbert16.OrdinaryProducers.mem_normalization_atoms _ _ _ _).2 ⟨i, rfl⟩)
    refine (eq yW).trans ((K.logarithm sign r.band i).overlap a (L i).representative ?_ ⟨dom yW, hy.1 i⟩)
    exact tag.trans ((E.logarithm_lift sign r.band i).trans (L i).same_lift.symm)
  rw [jet w, (jet_congr same w).eq_of_nhds]
  have total : C r.band ≤ ∑ j, C j := Finset.single_le_sum (f := C) (fun j _ => C0 j) (Finset.mem_univ _)
  have up : 0 ≤ C r.band * (s + 1) := mul_nonneg (C0 _) (by linarith)
  refine le_trans (Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left _ _)) |>.mpr (max_le (Real.one_le_exp up) bound))
    (mul_le_mul_of_nonneg_right total (by linarith))

#print axioms exists_germ_growth
#print axioms exists_normalization_growth

end Hilbert16.CleanRoom.Series
