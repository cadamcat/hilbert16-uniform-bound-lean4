import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.BandApproxAdd
import Hilbert16.OwningSymbols.Pending.BandApproxCongr
import Hilbert16.OwningSymbols.Pending.BandApproxMul
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.AmbientJetBounds
import Hilbert16.PacketCalculus.AmbientJetProducts
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-!
# Finite geometric solution of a band linear equation

Source: 04-calculus.tex:369–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Set Filter Classical
open scoped BigOperators Topology Classical

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}

private theorem fringe_scale_re_pos {a : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E a sign i) :
    0 < (((A.test a).geometry.determination sign i).scale i z).re := by
  have hdom : z ∈ ((A.test a).geometry.room sign i).domain :=
    BandRoom.belowSide_subset_domain _ (BandRoom.fringe_subset_belowSide _ hz.1)
  let path := (A.test a).path
  let geo := (A.test a).geometry
  have hlog : 1 < path.referenceLog i z.re := geo.reference_positive sign i i z.re hdom.1
  have hden : 0 < 1 + path.referenceLog i z.re := by linarith
  have hpos : 0 < path.scale i z.re / (1 + path.referenceLog i z.re) ^ geo.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos hden _)
  exact hpos.trans_le (geo.retained_buffer sign i i z le_rfl hdom)

private theorem jetBound_of_eventuallyEq {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {N : ℕ} {B : ℝ} (hfg : f =ᶠ[nhds x] g) (hg : JetBound g x N B) :
    JetBound f x N B := by
  intro w hw
  rw [(Hilbert16.Blueprint.complexIndependentJet_eventuallyEq hfg w).self_of_nhds]
  exact hg w hw

private theorem jetBound_const_val {d : ℕ} (κ : ℂ) (x : ComplexSpace d) (N : ℕ) :
    JetBound (fun _ : ComplexSpace d => κ) x N ‖κ‖ := by
  intro w hw
  cases w with
  | nil =>
    simp [complexIndependentJet]
  | cons slot rest =>
    rw [complexIndependentJet_const (slot :: rest) κ x (by simp)]
    simp

private theorem jetBound_zero_fun {d : ℕ} (x : ComplexSpace d) (N : ℕ) :
    JetBound (fun _ : ComplexSpace d => (0 : ℂ)) x N 0 := by
  simpa using jetBound_const_val (0 : ℂ) x N

private theorem jetBound_add_bound {d : ℕ} {f g : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {x : ComplexSpace d} (hx : x ∈ U) {N : ℕ}
    {A B : ℝ} (hfA : JetBound f x N A) (hgB : JetBound g x N B) :
    JetBound (fun y => f y + g y) x N (A + B) := by
  intro w hw
  rw [independentJet_add hU hf hg w hx]
  exact (norm_add_le _ _).trans (add_le_add (hfA w hw) (hgB w hw))

private theorem expRate_mono {G α β Y : ℝ} (hG : 0 ≤ G) (hα : α ≤ β) (hY : 0 ≤ Y) :
    G * Real.exp (α * Y) ≤ G * Real.exp (β * Y) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα hY)) hG

private theorem jetPrefactor_nonneg {d : ℕ} {G α Y : ℝ} {f : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {M : ℕ}
    (hf : JetBound f x M (G * Real.exp (α * Y))) : 0 ≤ G :=
  nonneg_of_mul_nonneg_left (JetBound.nonneg hf) (Real.exp_pos _)

private def emptyThreshold : RateThreshold m := ⟨[]⟩

private theorem emptyThreshold_family : FamilyThreshold A emptyThreshold := by
  intro e he
  simp [emptyThreshold] at he

private theorem emptyThreshold_ready {P : FreePath F} {u : ℝ} : emptyThreshold.Ready P u := by
  intro e he
  simp [emptyThreshold] at he

private def repConst {d : ℕ} (κ : ℂ) (t : Tag) (x : ComplexSpace d) :
    RepresentativeAt (liftedConstant Tag d κ) t x where
  representative := t
  contains := Set.mem_univ _
  same_lift := rfl

private theorem liftedConstant_value {d : ℕ} (κ : ℂ) (r : (liftedConstant Tag d κ).Representative) :
    (liftedConstant Tag d κ).value r = fun _ => κ := rfl

private theorem rep_of_fn_eq {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g)
    {t : Tag} {x : ComplexSpace d} (r : RepresentativeAt f t x) :
    ∃ s : RepresentativeAt g t x, g.value s.representative = f.value r.representative := by
  subst h
  exact ⟨r, rfl⟩

private theorem coefTail_zero_fn {p : Fin m} {π : Space p.val} :
    (CoefTail.zero C D p π).fn = fun _ => liftedConstant Tag (n + k) 0 := rfl

private theorem coefTail_add_fn {p : Fin m} {π : Space p.val} (x y : CoefTail C D p π) :
    (x.add y).fn = fun sign => liftedAdd (x.fn sign) (y.fn sign) := rfl

private theorem coefTail_mul_fn {p : Fin m} {π π' : Space p.val}
    (x : CoefTail C D p π) (y : CoefTail C D p π')
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (control : IndependentDerivatives.TailProductControl x.tail y.tail) :
    (x.mul y hπ hπ' control).fn = fun sign => liftedMul (x.fn sign) (y.fn sign) := rfl

private theorem coefTail_sum_fn {p : Fin m} {π : Space p.val}
    (xs : List (CoefTail C D p π)) (sign : Bool) :
    (CoefTail.sum xs).fn sign =
      ((xs.map fun z => z.fn sign).foldr liftedAdd (liftedConstant Tag (n + k) 0)) := by
  induction xs with
  | nil => simp [CoefTail.sum, coefTail_zero_fn]
  | cons z zs ih =>
    simp only [CoefTail.sum, List.foldr_cons, List.map_cons, coefTail_add_fn] at ih ⊢
    rw [ih]

private def pairLift (s₁ s₂ : TailSeries C D i hi) (sign : Bool) (q : ℝ × ℝ) :
    LiftedFunction Tag (n + k) :=
  liftedMul ((s₁.coef q.1).fn sign) ((s₂.coef q.2).fn sign)

private def pairFold (s₁ s₂ : TailSeries C D i hi) (sign : Bool) (ps : List (ℝ × ℝ)) :
    LiftedFunction Tag (n + k) :=
  (ps.map (pairLift s₁ s₂ sign)).foldr liftedAdd (liftedConstant Tag (n + k) 0)

private theorem pairFold_nil (s₁ s₂ : TailSeries C D i hi) (sign : Bool) :
    pairFold s₁ s₂ sign [] = liftedConstant Tag (n + k) 0 := by
  simp [pairFold]

private theorem pairFold_cons (s₁ s₂ : TailSeries C D i hi) (sign : Bool) (q : ℝ × ℝ)
    (ps : List (ℝ × ℝ)) :
    pairFold s₁ s₂ sign (q :: ps) =
      liftedAdd (pairLift s₁ s₂ sign q) (pairFold s₁ s₂ sign ps) := by
  simp [pairFold, List.map_cons, List.foldr_cons]

private theorem mul_coef_fn (s₁ s₂ : TailSeries C D i hi)
    (control : s₁.ProductControl s₂) (a : ℝ) (sign : Bool) :
    ((s₁.mul s₂ control).coef a).fn sign =
      pairFold s₁ s₂ sign ((TailSeries.pairs_finite s₁ s₂ a).toFinset.toList) := by
  dsimp only [TailSeries.mul]
  rw [coefTail_sum_fn, pairFold]
  refine congrArg (fun xs => List.foldr liftedAdd (liftedConstant Tag (n + k) 0) xs) ?_
  rw [List.map_map]
  conv_rhs => rw [← List.attach_map_val]
  refine List.map_congr_left ?_
  intro q _
  rw [Function.comp_apply, CoefTail.cast_fn, coefTail_mul_fn]
  rfl

private theorem add_coef_fn (x y : TailSeries C D i hi) (a : ℝ) (sign : Bool) :
    ((x.add y).coef a).fn sign =
      liftedAdd ((x.coef a).fn sign) ((y.coef a).fn sign) := rfl

private theorem zero_coef_fn (a : ℝ) (sign : Bool) :
    ((TailSeries.zero C D i hi).coef a).fn sign = liftedConstant Tag (n + k) 0 := by
  simp [TailSeries.zero, coefTail_zero_fn]

private theorem const_coef_fn (κ : ℂ) (sign : Bool) :
    ((TailSeries.constant C D i hi κ).coef 0).fn sign = liftedConstant Tag (n + k) κ := by
  dsimp [TailSeries.constant, TailSeries.later]
  rw [dite_eq_left (rfl : (0 : ℝ) = 0), CoefTail.cast_fn]
  rfl

private theorem later_absent_fn (y : CoefTail C D ⟨i.val + 1, hi⟩ 0) {a : ℝ}
    (ha : a ≠ 0) (sign : Bool) :
    ((TailSeries.later y).coef a).fn sign = liftedConstant Tag (n + k) 0 := by
  simp [TailSeries.later, dif_neg ha, coefTail_zero_fn]

private theorem mul_absent_fn (x y : TailSeries C D i hi)
    (control : x.ProductControl y) {a : ℝ}
    (ha : a ∉ (x.mul y control).support) (sign : Bool) :
    ((x.mul y control).coef a).fn sign = liftedConstant Tag (n + k) 0 := by
  have hempty : (TailSeries.pairs_finite x y a).toFinset = ∅ := by
    ext q
    simp only [Finset.notMem_empty, iff_false]
    intro hq
    have hset : q ∈ TailSeries.pairs x y a :=
      (Set.Finite.mem_toFinset _).mp hq
    exact ha (by
      simpa only [TailSeries.mul, Set.mem_image2] using
        ⟨q.1, hset.1, q.2, hset.2.1, hset.2.2⟩)
  rw [mul_coef_fn, show (TailSeries.pairs_finite x y a).toFinset.toList = [] by simp [hempty],
    pairFold_nil]

private theorem zero_repComplete : (TailSeries.zero C D i hi).RepComplete := by
  intro a _ha sign t x
  rw [zero_coef_fn]
  exact ⟨repConst 0 t x⟩

private theorem mul_repComplete (x y : TailSeries C D i hi)
    (control : x.ProductControl y) : (x.mul y control).RepComplete := by
  intro a ha sign t z
  rw [mul_absent_fn x y control ha sign]
  exact ⟨repConst 0 t z⟩

private theorem add_repComplete {x y : TailSeries C D i hi}
    (hx : x.RepComplete) (hy : y.RepComplete) : (x.add y).RepComplete := by
  intro a ha sign t z
  have hxa : a ∉ x.support := fun h => ha (Or.inl h)
  have hya : a ∉ y.support := fun h => ha (Or.inr h)
  rw [add_coef_fn]
  exact ⟨{
    representative := {
      lift := t
      repF := (hx a hxa sign t z).some.representative
      repG := (hy a hya sign t z).some.representative
      coherentF := (hx a hxa sign t z).some.same_lift
      coherentG := (hy a hya sign t z).some.same_lift }
    contains := ⟨(hx a hxa sign t z).some.contains, (hy a hya sign t z).some.contains⟩
    same_lift := rfl }⟩

private theorem listSum_repComplete (xs : List (TailSeries C D i hi))
    (h : ∀ s ∈ xs, s.RepComplete) :
    (TailSeries.listSum C D i hi xs).RepComplete := by
  induction xs with
  | nil =>
    simpa [TailSeries.listSum] using zero_repComplete
  | cons s xs ih =>
    simpa [TailSeries.listSum, List.foldr_cons] using
      add_repComplete (h s List.mem_cons_self)
        (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

private theorem terms_of_nonpos (s : TailSeries C D i hi) {c₀ : ℝ} (hc₀ : c₀ ≤ 0) :
    s.terms c₀ = ∅ := by
  ext a
  simp only [Finset.notMem_empty, iff_false]
  intro ha
  obtain ⟨hs, hlt⟩ := (TailSeries.mem_terms s c₀ a).mp ha
  linarith [s.nonneg a hs]

private theorem attach_sum_of_empty {s : Finset ℝ} (hs : s = ∅)
    (f : {a : ℝ // a ∈ s} → ℂ) : ∑ c' ∈ s.attach, f c' = 0 := by
  subst hs
  simp [Finset.attach_empty, Finset.sum_empty]

private theorem bandWeight_zero {sign : Bool} {lift : Tag} {x : ComplexSpace (n + k)}
    (ρ : RepresentativeAt (C.logarithm sign i i) lift x) :
    bandWeight ρ (0 : ℝ) = fun _ => (1 : ℂ) := by
  funext t
  unfold bandWeight
  rw [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]

private theorem representative_value_eventuallyEq {d : ℕ} (g : LiftedFunction Tag d)
    {lift : Tag} {x : ComplexSpace d} (r s : RepresentativeAt g lift x) :
    g.value r.representative =ᶠ[nhds x] g.value s.representative := by
  filter_upwards [(g.domain_open r.representative).mem_nhds r.contains,
    (g.domain_open s.representative).mem_nhds s.contains] with y hyr hys
  exact g.overlap r.representative s.representative
    (r.same_lift.trans s.same_lift.symm) ⟨hyr, hys⟩

private theorem bandApprox_loss_mono {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N N' : ℕ} {η η' c c' : ℝ}
    (h : BandApprox A E g s N η c) (hN : N' ≤ N) (hη : η ≤ η') (hc : c' ≤ c) :
    BandApprox A E g s N' η' c' := by
  refine ⟨h.smooth, ?_, ?_, ?_⟩
  · intro c₀ hc₀ hc₀lt a sign z hz
    exact h.reps c₀ hc₀ (hc₀lt.trans_le hc) a sign z hz
  · intro c₀ hc₀ hc₀lt
    obtain ⟨G, Hθ, hFam, hgrowth⟩ := h.coef_growth c₀ hc₀ (hc₀lt.trans_le hc)
    refine ⟨G, Hθ, hFam, ?_⟩
    intro a sign z hz hready r
    have hj := hgrowth a sign z hz hready r
    have hY := fringe_scale_re_pos hz
    exact JetBound.mono (expRate_mono (jetPrefactor_nonneg hj) hη hY.le)
      (JetBound.of_le hN hj)
  · intro c₀ hc₀
    obtain ⟨K, Hθ, hFam, hrest⟩ := h.approx c₀ (hc₀.trans hc)
    refine ⟨K, Hθ, hFam, ?_⟩
    intro a sign z hz hready ρ reps
    have hj := hrest a sign z hz hready ρ reps
    have hY := fringe_scale_re_pos hz
    have hrate : -(c₀ - η) ≤ -(c₀ - η') := by linarith
    exact JetBound.mono (expRate_mono (jetPrefactor_nonneg hj) hrate hY.le)
      (JetBound.of_le hN hj)

/-- The constant function `1` is the order-zero series `constant 1`. -/
private theorem approx_one {N : ℕ} {c : ℝ} (hc : 0 < c) :
    BandApprox A E (fun _ _ _ _ => (1 : ℂ)) (TailSeries.constant C D i hi 1) N 0 c := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _
    exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, contDiffOn_const⟩
  · intro t ht hlt a sign z _hz
    have ht0 : t = 0 := by
      simpa [TailSeries.constant, TailSeries.later, Set.mem_singleton_iff] using ht
    subst ht0
    rw [const_coef_fn]
    exact ⟨repConst (1 : ℂ) ((E a).lift sign ⟨i.val + 1, hi⟩) ((A.test a).input z)⟩
  · intro t ht hlt
    have ht0 : t = 0 := by
      simpa [TailSeries.constant, TailSeries.later, Set.mem_singleton_iff] using ht
    subst ht0
    refine ⟨1, emptyThreshold, emptyThreshold_family, ?_⟩
    intro a sign z hz _hready r
    have hfn : ((TailSeries.constant C D i hi (1 : ℂ)).coef 0).fn sign =
        liftedConstant Tag (n + k) (1 : ℂ) :=
      const_coef_fn (1 : ℂ) sign
    revert r
    rw [hfn]
    intro r
    simpa [liftedConstant_value] using
      (jetBound_const_val (1 : ℂ) ((A.test a).input z) N)
  · intro c₀ hc₀
    refine ⟨1, emptyThreshold, emptyThreshold_family, ?_⟩
    intro a sign z hz _hready ρ reps
    by_cases hnp : c₀ ≤ 0
    · have hempty := terms_of_nonpos (TailSeries.constant C D i hi (1 : ℂ)) hnp
      have hdiff : (fun y => (1 : ℂ) - ∑ c' ∈
            ((TailSeries.constant C D i hi (1 : ℂ)).terms c₀).attach,
            bandWeight ρ c'.1 y *
              (((TailSeries.constant C D i hi (1 : ℂ)).coef c'.1).fn sign).value
                (reps c'.1 c'.2).representative y) = fun _ => 1 := by
        funext y
        rw [attach_sum_of_empty hempty]
        simp
      rw [hdiff]
      have hY := (fringe_scale_re_pos hz).le
      apply JetBound.mono ?_ (jetBound_const_val (1 : ℂ) ((A.test a).input z) N)
      rw [norm_one, one_mul, sub_zero]
      exact (Real.one_le_exp_iff).2 (mul_nonneg (neg_nonneg.mpr hnp) hY)
    · have hpos : 0 < c₀ := lt_of_not_ge hnp
      have hterms : (TailSeries.constant C D i hi (1 : ℂ)).terms c₀ = {0} := by
        ext t
        simp only [TailSeries.mem_terms, Finset.mem_singleton, TailSeries.constant,
          TailSeries.later, Set.mem_singleton_iff]
        constructor
        · rintro ⟨ht, _⟩
          exact ht
        · rintro rfl
          exact ⟨rfl, hpos⟩
      have h0 : (0 : ℝ) ∈ (TailSeries.constant C D i hi (1 : ℂ)).terms c₀ := by
        rw [hterms]
        exact Finset.mem_singleton_self _
      have hfun : (fun y => (1 : ℂ) - ∑ c' ∈
            ((TailSeries.constant C D i hi (1 : ℂ)).terms c₀).attach,
            bandWeight ρ c'.1 y *
              (((TailSeries.constant C D i hi (1 : ℂ)).coef c'.1).fn sign).value
                (reps c'.1 c'.2).representative y) = fun _ => 0 := by
        funext y
        have hsum : ∑ c' ∈ ((TailSeries.constant C D i hi (1 : ℂ)).terms c₀).attach,
            bandWeight ρ c'.1 y *
              (((TailSeries.constant C D i hi (1 : ℂ)).coef c'.1).fn sign).value
                (reps c'.1 c'.2).representative y = (1 : ℂ) := by
          classical
          rw [Finset.sum_eq_single (⟨(0 : ℝ), h0⟩ : {a // a ∈ _})]
          · rw [bandWeight_zero]
            obtain ⟨srep, hsrep⟩ :=
              rep_of_fn_eq (const_coef_fn (1 : ℂ) sign) (reps (0 : ℝ) h0)
            rw [← hsrep, liftedConstant_value]
            simp
          · intro b _hb hne
            have hb0 : b.1 = 0 := by
              have hbmem : b.1 ∈ ({0} : Finset ℝ) := by
                rw [← hterms]
                exact b.2
              exact Finset.mem_singleton.mp hbmem
            exact absurd (Subtype.ext hb0) hne
          · intro hnot
            exact absurd (Finset.mem_attach _ _) hnot
        rw [hsum]
        simp
      rw [hfun]
      apply JetBound.mono ?_ (jetBound_zero_fun ((A.test a).input z) N)
      exact mul_nonneg zero_le_one (Real.exp_pos _).le

private theorem neumann_algebra {X b a r : ℂ} (P : ℕ) (h : X - b * X = a + r) :
    X - ∑ n ∈ Finset.range P, b ^ n * a =
      b ^ P * X + ∑ n ∈ Finset.range P, b ^ n * r := by
  induction P with
  | zero => simp
  | succ P ih =>
    have h1 : X - a = b * X + r := by
      calc
        X - a = (X - b * X) + b * X - a := by ring
        _ = (a + r) + b * X - a := by rw [h]
        _ = b * X + r := by ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    calc
      X - (∑ n ∈ Finset.range P, b ^ n * a + b ^ P * a)
          = (X - ∑ n ∈ Finset.range P, b ^ n * a) - b ^ P * a := by ring
      _ = (b ^ P * X + ∑ n ∈ Finset.range P, b ^ n * r) - b ^ P * a := by rw [ih]
      _ = b ^ P * (X - a) + ∑ n ∈ Finset.range P, b ^ n * r := by ring
      _ = b ^ P * (b * X + r) + ∑ n ∈ Finset.range P, b ^ n * r := by rw [h1]
      _ = b ^ (P + 1) * X + (∑ n ∈ Finset.range P, b ^ n * r + b ^ P * r) := by ring

private theorem support_mul_comm (x y : TailSeries C D i hi)
    (control : x.ProductControl y) (reverse : y.ProductControl x) :
    (x.mul y control).support = (y.mul x reverse).support := by
  ext a
  simp only [TailSeries.mul, Set.mem_image2]
  constructor
  · rintro ⟨a₁, h₁, a₂, h₂, rfl⟩
    exact ⟨a₂, h₂, a₁, h₁, add_comm _ _⟩
  · rintro ⟨a₁, h₁, a₂, h₂, rfl⟩
    exact ⟨a₂, h₂, a₁, h₁, add_comm _ _⟩

private theorem CoefAgree.refl (s : TailSeries C D i hi) (c : ℝ) : s.CoefAgree s c :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ _ _ _ =>
    ⟨fun r => ⟨r, EventuallyEq.rfl⟩, fun r => ⟨r, EventuallyEq.rfl⟩⟩⟩

private theorem CoefAgree.trans {s s' s'' : TailSeries C D i hi} {c : ℝ}
    (h₁ : s.CoefAgree s' c) (h₂ : s'.CoefAgree s'' c) : s.CoefAgree s'' c := by
  refine ⟨?_, ?_⟩
  · intro a ha
    exact (h₂.1 a ha).trans (h₁.1 a ha)
  · intro a ha hlt sign t x
    have ha' : a ∈ s'.support := (h₁.1 a hlt).2 ha
    refine ⟨?_, ?_⟩
    · intro r
      obtain ⟨r', hg⟩ := (h₁.2 a ha hlt sign t x).1 r
      obtain ⟨r'', hg'⟩ := (h₂.2 a ha' hlt sign t x).1 r'
      exact ⟨r'', hg'.trans hg⟩
    · intro r''
      obtain ⟨r', hg⟩ := (h₂.2 a ha' hlt sign t x).2 r''
      obtain ⟨r, hg'⟩ := (h₁.2 a ha hlt sign t x).2 r'
      exact ⟨r, hg.trans hg'⟩

private theorem listSum_coef_fn (xs : List (TailSeries C D i hi)) (a : ℝ) (sign : Bool) :
    ((TailSeries.listSum C D i hi xs).coef a).fn sign =
      ((xs.map fun s => (s.coef a).fn sign).foldr liftedAdd
        (liftedConstant Tag (n + k) 0)) := by
  induction xs with
  | nil => simp [TailSeries.listSum, zero_coef_fn]
  | cons s xs ih =>
    simp only [TailSeries.listSum, List.foldr_cons, List.map_cons, add_coef_fn]
    rw [← TailSeries.listSum, ih]

private theorem pow_absent_fn {s : TailSeries C D i hi} {δ : ℝ}
    (pay : ∀ n, s.PowerControl n)
    (hδ : 0 < δ) (hδa : ∀ a ∈ s.support, δ ≤ a) {q : ℕ} {a : ℝ}
    (hn : ⌊a / δ⌋₊ < q) (sign : Bool) :
    ((s.pow q (pay q)).coef a).fn sign = liftedConstant Tag (n + k) 0 := by
  have hnot : a ∉ (s.pow q (pay q)).support := by
    intro hs
    have hlow := TailSeries.pow_support_lower s hδa q (pay q) a hs
    have hle : (q : ℝ) ≤ a / δ := (le_div_iff₀ hδ).2 hlow
    have := Nat.le_floor hle
    omega
  cases q with
  | zero =>
    simp at hn
  | succ q =>
    exact mul_absent_fn (s.pow q (pay q)) s ((pay (q+1)).2 (pay q)) hnot sign

private theorem geom_coef_fn {s : TailSeries C D i hi} (pay : ∀ n, s.PowerControl n) (hs : s.Positive) (a : ℝ) (sign : Bool) :
    ((s.geom hs pay).coef a).fn sign =
      (((List.range (⌊a / (s.exists_lower hs).choose⌋₊ + 1)).map fun n =>
        ((s.pow n (pay n)).coef a).fn sign).foldr liftedAdd (liftedConstant Tag (n + k) 0)) := by
  simp only [TailSeries.geom, TailSeries.locSum, coefTail_sum_fn, List.map_map]
  rfl

/-- Adding a zero coefficient does not change germs. -/
private theorem add_zero_match {d : ℕ} {F : LiftedFunction Tag d} {t : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt F t x) :
    ∃ s : RepresentativeAt (liftedAdd F (liftedConstant Tag d 0)) t x,
      (liftedAdd F (liftedConstant Tag d 0)).value s.representative =
        F.value r.representative := by
  refine ⟨{
    representative := {
      lift := t
      repF := r.representative
      repG := t
      coherentF := r.same_lift
      coherentG := rfl }
    contains := ⟨r.contains, Set.mem_univ _⟩
    same_lift := rfl }, ?_⟩
  funext y
  simp [liftedAdd, liftedConstant]

private theorem add_zero_match_inv {d : ℕ} {F : LiftedFunction Tag d} {t : Tag}
    {x : ComplexSpace d}
    (s : RepresentativeAt (liftedAdd F (liftedConstant Tag d 0)) t x) :
    ∃ r : RepresentativeAt F t x,
      (liftedAdd F (liftedConstant Tag d 0)).value s.representative =
        F.value r.representative := by
  refine ⟨{
    representative := s.representative.repF
    contains := s.contains.1
    same_lift := s.representative.coherentF.trans s.same_lift }, ?_⟩
  funext y
  simp [liftedAdd, liftedConstant]

/-- Two lifted functions have the same germs at every point. -/
private def GermEq {d : ℕ} (F G : LiftedFunction Tag d) : Prop :=
  ∀ (t : Tag) (x : ComplexSpace d),
    (∀ r : RepresentativeAt F t x, ∃ s : RepresentativeAt G t x,
      G.value s.representative =ᶠ[nhds x] F.value r.representative) ∧
    (∀ s : RepresentativeAt G t x, ∃ r : RepresentativeAt F t x,
      G.value s.representative =ᶠ[nhds x] F.value r.representative)

private theorem germEq_refl {d : ℕ} (F : LiftedFunction Tag d) : GermEq F F :=
  fun _ _ => ⟨fun r => ⟨r, EventuallyEq.rfl⟩, fun r => ⟨r, EventuallyEq.rfl⟩⟩

private theorem germEq_symm {d : ℕ} {F G : LiftedFunction Tag d} (h : GermEq F G) : GermEq G F := by
  intro t x
  obtain ⟨h₁, h₂⟩ := h t x
  exact ⟨fun s => (h₂ s).imp fun r hr => hr.symm, fun r => (h₁ r).imp fun s hs => hs.symm⟩

private theorem germEq_trans {d : ℕ} {F G H : LiftedFunction Tag d}
    (hFG : GermEq F G) (hGH : GermEq G H) : GermEq F H := by
  intro t x
  obtain ⟨h₁, h₂⟩ := hFG t x
  obtain ⟨k₁, k₂⟩ := hGH t x
  exact ⟨fun r => (h₁ r).elim fun s hs => (k₁ s).elim fun u hu => ⟨u, hu.trans hs⟩,
    fun u => (k₂ u).elim fun s hs => (h₂ s).elim fun r hr => ⟨r, hs.trans hr⟩⟩

private theorem germEq_of_eq {d : ℕ} {F G : LiftedFunction Tag d} (h : F = G) : GermEq F G := by
  subst h
  exact germEq_refl F

private def mulRepAt {d : ℕ} {F G : LiftedFunction Tag d} {lift : Tag} {x : ComplexSpace d}
    (rF : RepresentativeAt F lift x) (rG : RepresentativeAt G lift x) :
    RepresentativeAt (liftedMul F G) lift x where
  representative :=
    { lift := lift
      repF := rF.representative
      repG := rG.representative
      coherentF := rF.same_lift
      coherentG := rG.same_lift }
  contains := ⟨rF.contains, rG.contains⟩
  same_lift := rfl

private theorem mulRepAt_value {d : ℕ} {F G : LiftedFunction Tag d} {lift : Tag}
    {x : ComplexSpace d} (rF : RepresentativeAt F lift x) (rG : RepresentativeAt G lift x)
    (y : ComplexSpace d) :
    (liftedMul F G).value (mulRepAt rF rG).representative y =
      F.value rF.representative y * G.value rG.representative y := rfl

private def addRepAt {d : ℕ} {F G : LiftedFunction Tag d} {lift : Tag} {x : ComplexSpace d}
    (rF : RepresentativeAt F lift x) (rG : RepresentativeAt G lift x) :
    RepresentativeAt (liftedAdd F G) lift x where
  representative :=
    { lift := lift
      repF := rF.representative
      repG := rG.representative
      coherentF := rF.same_lift
      coherentG := rG.same_lift }
  contains := ⟨rF.contains, rG.contains⟩
  same_lift := rfl

private theorem addRepAt_value {d : ℕ} {F G : LiftedFunction Tag d} {lift : Tag}
    {x : ComplexSpace d} (rF : RepresentativeAt F lift x) (rG : RepresentativeAt G lift x)
    (y : ComplexSpace d) :
    (liftedAdd F G).value (addRepAt rF rG).representative y =
      F.value rF.representative y + G.value rG.representative y := rfl

private theorem germEq_liftedAdd {d : ℕ} {F F' G G' : LiftedFunction Tag d}
    (hF : GermEq F F') (hG : GermEq G G') :
    GermEq (liftedAdd F G) (liftedAdd F' G') := by
  intro t x
  constructor
  · intro r
    let rF : RepresentativeAt F t x :=
      ⟨r.representative.repF, r.contains.1, r.representative.coherentF.trans r.same_lift⟩
    let rG : RepresentativeAt G t x :=
      ⟨r.representative.repG, r.contains.2, r.representative.coherentG.trans r.same_lift⟩
    obtain ⟨sF, hsF⟩ := (hF t x).1 rF
    obtain ⟨sG, hsG⟩ := (hG t x).1 rG
    refine ⟨addRepAt sF sG, ?_⟩
    filter_upwards [hsF, hsG] with y hyF hyG
    rw [addRepAt_value, hyF, hyG]
    rfl
  · intro s
    let sF : RepresentativeAt F' t x :=
      ⟨s.representative.repF, s.contains.1, s.representative.coherentF.trans s.same_lift⟩
    let sG : RepresentativeAt G' t x :=
      ⟨s.representative.repG, s.contains.2, s.representative.coherentG.trans s.same_lift⟩
    obtain ⟨rF, hrF⟩ := (hF t x).2 sF
    obtain ⟨rG, hrG⟩ := (hG t x).2 sG
    refine ⟨addRepAt rF rG, ?_⟩
    filter_upwards [hrF, hrG] with y hyF hyG
    rw [addRepAt_value]
    change F'.value s.representative.repF y + G'.value s.representative.repG y = _
    rw [hyF, hyG]

private theorem germEq_liftedMul {d : ℕ} {F F' G G' : LiftedFunction Tag d}
    (hF : GermEq F F') (hG : GermEq G G') :
    GermEq (liftedMul F G) (liftedMul F' G') := by
  intro t x
  constructor
  · intro r
    let rF : RepresentativeAt F t x :=
      ⟨r.representative.repF, r.contains.1, r.representative.coherentF.trans r.same_lift⟩
    let rG : RepresentativeAt G t x :=
      ⟨r.representative.repG, r.contains.2, r.representative.coherentG.trans r.same_lift⟩
    obtain ⟨sF, hsF⟩ := (hF t x).1 rF
    obtain ⟨sG, hsG⟩ := (hG t x).1 rG
    refine ⟨mulRepAt sF sG, ?_⟩
    filter_upwards [hsF, hsG] with y hyF hyG
    rw [mulRepAt_value, hyF, hyG]
    rfl
  · intro s
    let sF : RepresentativeAt F' t x :=
      ⟨s.representative.repF, s.contains.1, s.representative.coherentF.trans s.same_lift⟩
    let sG : RepresentativeAt G' t x :=
      ⟨s.representative.repG, s.contains.2, s.representative.coherentG.trans s.same_lift⟩
    obtain ⟨rF, hrF⟩ := (hF t x).2 sF
    obtain ⟨rG, hrG⟩ := (hG t x).2 sG
    refine ⟨mulRepAt rF rG, ?_⟩
    filter_upwards [hrF, hrG] with y hyF hyG
    rw [mulRepAt_value]
    change F'.value s.representative.repF y * G'.value s.representative.repG y = _
    rw [hyF, hyG]

private theorem germEq_assoc {d : ℕ} (F G H : LiftedFunction Tag d) :
    GermEq (liftedAdd (liftedAdd F G) H) (liftedAdd F (liftedAdd G H)) := by
  intro t x
  constructor
  · intro r
    let rFG : RepresentativeAt (liftedAdd F G) t x :=
      ⟨r.representative.repF, r.contains.1, r.representative.coherentF.trans r.same_lift⟩
    let rH : RepresentativeAt H t x :=
      ⟨r.representative.repG, r.contains.2, r.representative.coherentG.trans r.same_lift⟩
    let rF : RepresentativeAt F t x :=
      ⟨rFG.representative.repF, rFG.contains.1, rFG.representative.coherentF.trans rFG.same_lift⟩
    let rG : RepresentativeAt G t x :=
      ⟨rFG.representative.repG, rFG.contains.2, rFG.representative.coherentG.trans rFG.same_lift⟩
    refine ⟨addRepAt rF (addRepAt rG rH), ?_⟩
    apply EventuallyEq.of_eq
    funext y
    rw [addRepAt_value, addRepAt_value]
    have hL : (liftedAdd (liftedAdd F G) H).value r.representative y =
        (F.value rF.representative y + G.value rG.representative y) + H.value rH.representative y := by
      show (liftedAdd F G).value rFG.representative y + H.value rH.representative y = _
      rfl
    rw [hL, add_assoc]
  · intro r
    let rF : RepresentativeAt F t x :=
      ⟨r.representative.repF, r.contains.1, r.representative.coherentF.trans r.same_lift⟩
    let rGH : RepresentativeAt (liftedAdd G H) t x :=
      ⟨r.representative.repG, r.contains.2, r.representative.coherentG.trans r.same_lift⟩
    let rG : RepresentativeAt G t x :=
      ⟨rGH.representative.repF, rGH.contains.1, rGH.representative.coherentF.trans rGH.same_lift⟩
    let rH : RepresentativeAt H t x :=
      ⟨rGH.representative.repG, rGH.contains.2, rGH.representative.coherentG.trans rGH.same_lift⟩
    refine ⟨addRepAt (addRepAt rF rG) rH, ?_⟩
    apply EventuallyEq.of_eq
    funext y
    rw [addRepAt_value, addRepAt_value]
    have hL : (liftedAdd F (liftedAdd G H)).value r.representative y =
        F.value rF.representative y + (G.value rG.representative y + H.value rH.representative y) := by
      show F.value rF.representative y + (liftedAdd G H).value rGH.representative y = _
      rfl
    rw [hL]
    exact (add_assoc _ _ _).symm

private theorem zero_add_match {d : ℕ} {F : LiftedFunction Tag d} {t : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt F t x) :
    ∃ s : RepresentativeAt (liftedAdd (liftedConstant Tag d 0) F) t x,
      (liftedAdd (liftedConstant Tag d 0) F).value s.representative =
        F.value r.representative := by
  refine ⟨addRepAt (repConst 0 t x) r, ?_⟩
  funext y
  rw [addRepAt_value, liftedConstant_value]
  simp

private theorem zero_add_match_inv {d : ℕ} {F : LiftedFunction Tag d} {t : Tag}
    {x : ComplexSpace d}
    (s : RepresentativeAt (liftedAdd (liftedConstant Tag d 0) F) t x) :
    ∃ r : RepresentativeAt F t x,
      (liftedAdd (liftedConstant Tag d 0) F).value s.representative =
        F.value r.representative := by
  refine ⟨{
    representative := s.representative.repG
    contains := s.contains.2
    same_lift := s.representative.coherentG.trans s.same_lift }, ?_⟩
  funext y
  simp [liftedAdd, liftedConstant]

private theorem germEq_add_zero {d : ℕ} (F : LiftedFunction Tag d) :
    GermEq (liftedAdd F (liftedConstant Tag d 0)) F := by
  intro t x
  constructor
  · intro r
    obtain ⟨s, hs⟩ := add_zero_match_inv r
    exact ⟨s, EventuallyEq.of_eq hs.symm⟩
  · intro r
    obtain ⟨s, hs⟩ := add_zero_match r
    exact ⟨s, EventuallyEq.of_eq hs.symm⟩

private theorem germEq_zero_add {d : ℕ} (F : LiftedFunction Tag d) :
    GermEq (liftedAdd (liftedConstant Tag d 0) F) F := by
  intro t x
  constructor
  · intro r
    obtain ⟨s, hs⟩ := zero_add_match_inv r
    exact ⟨s, EventuallyEq.of_eq hs.symm⟩
  · intro r
    obtain ⟨s, hs⟩ := zero_add_match r
    exact ⟨s, EventuallyEq.of_eq hs.symm⟩

private theorem germEq_foldr_map {α : Type} {d : ℕ} (ps : List α)
    (F G : α → LiftedFunction Tag d) (h : ∀ q ∈ ps, GermEq (F q) (G q)) :
    GermEq ((ps.map F).foldr liftedAdd (liftedConstant Tag d 0))
      ((ps.map G).foldr liftedAdd (liftedConstant Tag d 0)) := by
  induction ps with
  | nil =>
    simpa using germEq_refl (liftedConstant Tag d 0)
  | cons q ps ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact germEq_liftedAdd (h q List.mem_cons_self)
      (ih fun q' hq => h q' (List.mem_cons_of_mem _ hq))

private theorem germEq_fold_append {d : ℕ} (fs gs : List (LiftedFunction Tag d)) :
    GermEq ((fs ++ gs).foldr liftedAdd (liftedConstant Tag d 0))
      (liftedAdd (fs.foldr liftedAdd (liftedConstant Tag d 0))
        (gs.foldr liftedAdd (liftedConstant Tag d 0))) := by
  induction fs with
  | nil =>
    simpa using germEq_symm (germEq_zero_add (gs.foldr liftedAdd (liftedConstant Tag d 0)))
  | cons f fs ih =>
    have hL : ((f :: fs) ++ gs).foldr liftedAdd (liftedConstant Tag d 0) =
        liftedAdd f ((fs ++ gs).foldr liftedAdd (liftedConstant Tag d 0)) := by
      simp
    have hR : liftedAdd (((f :: fs).foldr liftedAdd (liftedConstant Tag d 0)))
          (gs.foldr liftedAdd (liftedConstant Tag d 0)) =
        liftedAdd (liftedAdd f (fs.foldr liftedAdd (liftedConstant Tag d 0)))
          (gs.foldr liftedAdd (liftedConstant Tag d 0)) := by
      simp
    rw [hL, hR]
    exact germEq_trans (germEq_liftedAdd (germEq_refl f) ih)
      (germEq_symm (germEq_assoc f _ _))

private theorem germEq_const_fold {d : ℕ} (gs : List (LiftedFunction Tag d))
    (hgs : ∀ g ∈ gs, g = liftedConstant Tag d 0) :
    GermEq (gs.foldr liftedAdd (liftedConstant Tag d 0)) (liftedConstant Tag d 0) := by
  induction gs with
  | nil =>
    exact germEq_refl _
  | cons g gs ih =>
    exact germEq_trans
      (germEq_liftedAdd (germEq_of_eq (hgs g List.mem_cons_self))
        (ih fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')))
      (germEq_zero_add _)

private theorem germEq_append_zeros {d : ℕ} (fs gs : List (LiftedFunction Tag d))
    (hgs : ∀ g ∈ gs, g = liftedConstant Tag d 0) :
    GermEq ((fs ++ gs).foldr liftedAdd (liftedConstant Tag d 0))
      (fs.foldr liftedAdd (liftedConstant Tag d 0)) :=
  germEq_trans (germEq_fold_append fs gs)
    (germEq_trans (germEq_liftedAdd (germEq_refl _) (germEq_const_fold gs hgs))
      (germEq_add_zero _))

private theorem pow_repComplete (s : TailSeries C D i hi)
    (pay : ∀ n, s.PowerControl n) (q : ℕ) : (s.pow q (pay q)).RepComplete := by
  cases q with
  | zero =>
    intro a ha sign t x
    have hne : a ≠ 0 := by
      intro heq
      apply ha
      simp [TailSeries.pow, TailSeries.powerConstruction, TailSeries.constant, TailSeries.later, Set.mem_singleton_iff, heq]
    dsimp [TailSeries.pow, TailSeries.powerConstruction, TailSeries.constant]
    rw [later_absent_fn _ hne sign]
    exact ⟨repConst (0 : ℂ) t x⟩
  | succ q =>
    exact mul_repComplete (s.pow q (pay q)) s ((pay (q+1)).2 (pay q))

private theorem mem_listSum_support (xs : List (TailSeries C D i hi)) (a : ℝ) :
    a ∈ (TailSeries.listSum C D i hi xs).support ↔ ∃ s ∈ xs, a ∈ s.support := by
  induction xs with
  | nil =>
    simp [TailSeries.listSum, TailSeries.zero]
  | cons s xs ih =>
    unfold TailSeries.listSum
    simp only [List.foldr_cons]
    rw [show xs.foldr TailSeries.add (TailSeries.zero C D i hi) =
      TailSeries.listSum C D i hi xs from rfl, TailSeries.add]
    simp only [Set.mem_union]
    constructor
    · rintro (hs | hxs)
      · exact ⟨s, List.mem_cons_self, hs⟩
      · obtain ⟨t, ht, ha⟩ := ih.mp hxs
        exact ⟨t, List.mem_cons_of_mem _ ht, ha⟩
    · rintro ⟨t, ht, ha⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact Or.inl ha
      · exact Or.inr (ih.mpr ⟨t, ht, ha⟩)

private theorem range_split (p q : ℕ) :
    List.range (p + q) = List.range p ++ (List.range q).map (fun j => p + j) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.add_succ, List.range_succ, ih, List.range_succ, List.map_append]
    simp [Nat.add_succ, Nat.succ_eq_add_one]

private theorem solve_budget {s : TailSeries C D i hi} (hs : s.Positive) {L c : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) :
    c + L < (s.solveTerms hs L c : ℝ) * min c (s.exists_lower hs).choose := by
  set δB : ℝ := (s.exists_lower hs).choose
  set κ : ℝ := min c δB
  have hκ : 0 < κ := lt_min hc (s.exists_lower hs).choose_spec.1
  have hdiv : 0 ≤ (c + L) / κ := div_nonneg (add_nonneg hc.le hL) hκ.le
  have hlt : (c + L) / κ < (s.solveTerms hs L c : ℝ) := by
    unfold TailSeries.solveTerms
    exact (Nat.floor_lt hdiv).mp (Nat.lt_succ_self _)
  rw [div_lt_iff₀ hκ] at hlt
  simpa [mul_comm, κ] using hlt

private theorem coefAgree_mul_right {s y y' : TailSeries C D i hi} {c₀ : ℝ}
    (hy : y.CoefAgree y' c₀) (left : s.ProductControl y) (right : s.ProductControl y') :
    (s.mul y left).CoefAgree (s.mul y' right) c₀ := by
  refine ⟨?_, ?_⟩
  · intro a ha
    simp only [TailSeries.mul, Set.mem_image2]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      have hvlt : v < c₀ := by linarith [s.nonneg u hu]
      exact ⟨u, hu, v, (hy.1 v hvlt).1 hv, rfl⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      have hvlt : v < c₀ := by linarith [s.nonneg u hu]
      exact ⟨u, hu, v, (hy.1 v hvlt).2 hv, rfl⟩
  · intro a ha hlt sign
    have hpairs : (TailSeries.pairs_finite s y a).toFinset =
        (TailSeries.pairs_finite s y' a).toFinset := by
      ext q
      simp only [Set.Finite.mem_toFinset, TailSeries.pairs, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hu, hv, hsum⟩
        have hvlt : q.2 < c₀ := by linarith [s.nonneg q.1 hu, hlt, hsum]
        exact ⟨hu, (hy.1 q.2 hvlt).2 hv, hsum⟩
      · rintro ⟨hu, hv, hsum⟩
        have hvlt : q.2 < c₀ := by linarith [s.nonneg q.1 hu, hlt, hsum]
        exact ⟨hu, (hy.1 q.2 hvlt).1 hv, hsum⟩
    let ps := (TailSeries.pairs_finite s y a).toFinset.toList
    have hps : (TailSeries.pairs_finite s y' a).toFinset.toList = ps := by
      simp [ps, hpairs]
    have hgerm : GermEq (pairFold s y sign ps) (pairFold s y' sign ps) := by
      have hfold := germEq_foldr_map ps (pairLift s y sign) (pairLift s y' sign) ?_
      simpa [pairFold] using hfold
      intro q hq
      have hset : q ∈ TailSeries.pairs s y a := by
        have hfin : q ∈ (TailSeries.pairs_finite s y a).toFinset :=
          (Finset.mem_toList).1 (by simpa [ps] using hq)
        exact (Set.Finite.mem_toFinset _).1 hfin
      have hv : q.2 ∈ y.support := hset.2.1
      have hvlt : q.2 < c₀ := by
        have hu : q.1 ∈ s.support := hset.1
        linarith [s.nonneg q.1 hu, hlt, hset.2.2]
      apply germEq_liftedMul (germEq_refl _)
      exact hy.2 q.2 hv hvlt sign
    rw [mul_coef_fn, mul_coef_fn, hps]
    exact hgerm

set_option maxHeartbeats 2000000 in
private theorem coefAgree_pow_trunc {s : TailSeries C D i hi} (pay : ∀ n, s.PowerControl n)
    (hs : s.Positive) {L c₀ : ℝ}
    (hc : 0 < c₀) (hL : 0 ≤ L) :
    (TailSeries.listSum C D i hi ((List.range (s.solveTerms hs L c₀)).map (fun n => s.pow n (pay n)))).CoefAgree
      (s.geom hs pay) c₀ := by
  set δB : ℝ := (s.exists_lower hs).choose
  set P : ℕ := s.solveTerms hs L c₀
  have hδB := (s.exists_lower hs).choose_spec
  have hbudget := solve_budget hs hc hL
  have hκδ : min c₀ δB ≤ δB := min_le_right _ _
  refine ⟨?_, ?_⟩
  · intro a ha
    constructor
    · intro hgeom
      have hmem : a ∈ ⋃ n, (s.pow n (pay n)).support := by
        simpa [TailSeries.geom, TailSeries.locSum] using hgeom
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
      have hlow := TailSeries.pow_support_lower s hδB.2 n (pay n) a hn
      have haP : a < (P : ℝ) * δB := by
        have hle : (P : ℝ) * min c₀ δB ≤ (P : ℝ) * δB :=
          mul_le_mul_of_nonneg_left hκδ (Nat.cast_nonneg _)
        linarith [hbudget, ha]
      have hnlt : (n : ℝ) < P := by
        have : (n : ℝ) * δB < (P : ℝ) * δB := lt_of_le_of_lt hlow haP
        exact lt_of_mul_lt_mul_right this hδB.1.le
      have hnP : n < P := by exact_mod_cast hnlt
      exact (mem_listSum_support _ a).2
        ⟨s.pow n (pay n), List.mem_map.mpr ⟨n, List.mem_range.mpr hnP, rfl⟩, hn⟩
    · intro hpow
      obtain ⟨t, ht, hat⟩ := (mem_listSum_support _ a).1 hpow
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp ht
      simpa [TailSeries.geom, TailSeries.locSum, Set.mem_iUnion] using ⟨n, hat⟩
  · intro a ha hlt sign
    have ha0 : 0 ≤ a := by
      obtain ⟨t, ht, hat⟩ := (mem_listSum_support _ a).1 ha
      exact t.nonneg a hat
    have hfloor : ⌊a / δB⌋₊ + 1 ≤ P := by
      have hdiv : a / δB < (P : ℝ) := by
        rw [div_lt_iff₀ hδB.1]
        have hle : (P : ℝ) * min c₀ δB ≤ (P : ℝ) * δB :=
          mul_le_mul_of_nonneg_left hκδ (Nat.cast_nonneg _)
        linarith [hbudget, hlt]
      have hnn : 0 ≤ a / δB := div_nonneg ha0 hδB.1.le
      have hfl : ⌊a / δB⌋₊ < P := (Nat.floor_lt hnn).mpr hdiv
      omega
    let m0 : ℕ := ⌊a / δB⌋₊ + 1
    let rest : ℕ := P - m0
    have hmP : m0 + rest = P := Nat.add_sub_of_le hfloor
    have hzero : ∀ g ∈ ((List.range rest).map fun j =>
        ((s.pow (m0 + j) (pay (m0 + j))).coef a).fn sign), g = liftedConstant Tag (n + k) 0 := by
      intro g hg
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
      refine pow_absent_fn pay hδB.1 hδB.2 ?_ sign
      have : ⌊a / δB⌋₊ < m0 + j := by
        dsimp [m0]
        omega
      exact this
    have hlist : (List.range P).map (fun q => ((s.pow q (pay q)).coef a).fn sign) =
        ((List.range m0).map fun q => ((s.pow q (pay q)).coef a).fn sign) ++
          ((List.range rest).map fun j => ((s.pow (m0 + j) (pay (m0 + j))).coef a).fn sign) := by
      have hrange : List.range P = List.range m0 ++ (List.range rest).map (fun j => m0 + j) := by
        rw [← hmP]
        exact range_split m0 rest
      rw [hrange, List.map_append, List.map_map]
      rfl
    have hfold : GermEq
        (((List.range P).map fun q => ((s.pow q (pay q)).coef a).fn sign).foldr liftedAdd
          (liftedConstant Tag (n + k) 0))
        (((List.range m0).map fun q => ((s.pow q (pay q)).coef a).fn sign).foldr liftedAdd
          (liftedConstant Tag (n + k) 0)) := by
      rw [hlist]
      exact germEq_append_zeros _ _ hzero
    have hmap : (((List.range P).map (fun n => s.pow n (pay n))).map fun t => (t.coef a).fn sign) =
        (List.range P).map fun q => ((s.pow q (pay q)).coef a).fn sign := by
      simp [List.map_map]
    rw [listSum_coef_fn, geom_coef_fn, hmap]
    exact hfold

private theorem foldr_add_eq_sum (l : List ℂ) (a : ℂ) :
    l.foldr (· + ·) a = l.foldr (· + ·) 0 + a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, ih]
    ring

private theorem map_range_foldr_sum (m : ℕ) (f : ℕ → ℂ) :
    ((List.range m).map f).foldr (· + ·) 0 = ∑ q ∈ Finset.range m, f q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.foldr_append, Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    rw [foldr_add_eq_sum ((List.range m).map f) (f m + 0), ih]
    ring

private theorem approx_zero {N : ℕ} {η c₀ : ℝ} :
    BandApprox A E (fun _ _ _ _ => (0 : ℂ)) (TailSeries.zero C D i hi) N η c₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _
    exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, contDiffOn_const⟩
  · intro t ht
    simp [TailSeries.zero] at ht
  · intro t ht
    simp [TailSeries.zero] at ht
  · intro c₁ _hc₁
    refine ⟨0, emptyThreshold, emptyThreshold_family, ?_⟩
    intro a sign z hz _hready ρ reps
    have hempty : (TailSeries.zero C D i hi).terms c₁ = ∅ := by
      ext t
      simp [TailSeries.mem_terms, TailSeries.zero]
    have hfun : (fun y => (0 : ℂ) - ∑ c' ∈ ((TailSeries.zero C D i hi).terms c₁).attach,
          bandWeight ρ c'.1 y *
            (((TailSeries.zero C D i hi).coef c'.1).fn sign).value
              (reps c'.1 c'.2).representative y) = fun _ => 0 := by
      funext y
      rw [attach_sum_of_empty hempty]
      simp
    rw [hfun]
    simpa [zero_mul] using jetBound_zero_fun ((A.test a).input z) N

private theorem approx_pow {b₀ : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {sB : TailSeries C D i hi} {N : ℕ} {η δ1 c₀ : ℝ}
    (pay : ∀ n, sB.PowerControl n)
    (hb : BandApprox A E b₀ sB N η c₀) (B : DifferentiatedPacketBounds A E)
    (hNW : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ W.derivatives)
    (hη : 0 ≤ η) (hδ1 : 0 < δ1) (hc : 0 < c₀) (q : ℕ) :
    BandApprox A E (fun a sign z y => (b₀ a sign z y) ^ q) (sB.pow q (pay q)) N
      ((q : ℝ) * (η + δ1)) c₀ := by
  induction q with
  | zero =>
    have h0 : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) * (η + δ1) := by
      simp
    have h : BandApprox A E (fun _ _ _ _ => (1 : ℂ)) (TailSeries.constant C D i hi 1) N
        (((0 : ℕ) : ℝ) * (η + δ1)) c₀ :=
      bandApprox_loss_mono (approx_one hc) le_rfl h0 le_rfl
    have hseries : sB.pow 0 (pay 0) = TailSeries.constant C D i hi (1 : ℂ) := rfl
    have hfun : (fun _ _ _ _ => (1 : ℂ)) =
        fun a sign z y => (b₀ a sign z y) ^ 0 := by
      funext a sign z y
      simp
    rw [← hseries, hfun] at h
    exact h
  | succ q ih =>
    have hmul := BandApprox.mul ih hb B hNW
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hη hδ1.le)) hη hδ1 hc.le ((pay (q+1)).2 (pay q))
    have heq : (q : ℝ) * (η + δ1) + η + δ1 = ((q + 1 : ℕ) : ℝ) * (η + δ1) := by
      push_cast
      ring
    have hfun : (fun a sign z y => (b₀ a sign z y) ^ q * b₀ a sign z y) =
        fun a sign z y => (b₀ a sign z y) ^ (q + 1) := by
      funext a sign z y
      rw [pow_succ]
    rw [hfun, heq] at hmul
    exact hmul

private theorem approx_pow_list {b₀ : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {sB : TailSeries C D i hi} {N : ℕ} {η δ1 c₀ η₀ : ℝ}
    (pay : ∀ n, sB.PowerControl n)
    (hb : BandApprox A E b₀ sB N η c₀) (B : DifferentiatedPacketBounds A E)
    (hNW : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ W.derivatives)
    (hη : 0 ≤ η) (hδ1 : 0 < δ1) (hc : 0 < c₀) (ns : List ℕ)
    (hη₀ : ∀ q ∈ ns, (q : ℝ) * (η + δ1) ≤ η₀) :
    BandApprox A E
      (fun a sign z y => ((ns.map fun q => (b₀ a sign z y) ^ q).foldr (· + ·) 0))
      (TailSeries.listSum C D i hi (ns.map (fun n => sB.pow n (pay n)))) N η₀ c₀ := by
  induction ns with
  | nil =>
    exact approx_zero
  | cons q ns ih =>
    have hhead := bandApprox_loss_mono (approx_pow pay hb B hNW hη hδ1 hc q) le_rfl
      (hη₀ q List.mem_cons_self) le_rfl
    have htail := ih fun m hm => hη₀ m (List.mem_cons_of_mem _ hm)
    exact BandApprox.add hhead htail (pow_repComplete sB pay q)
      (listSum_repComplete _ fun s hs => by
        obtain ⟨m, _, rfl⟩ := List.mem_map.mp hs
        exact pow_repComplete sB pay m)

private theorem jetBound_sublists {d : ℕ} {f : ComplexSpace d → ℂ} {x : ComplexSpace d}
    {N : ℕ} {B : ℝ} (hJ : JetBound f x N B) {word : List (ComplexDerivativeSlot d)}
    (hw : word.length ≤ N) {w : List (ComplexDerivativeSlot d)} (hsub : w.Sublist word) :
    ‖complexIndependentJet w f x‖ ≤ B :=
  hJ w ((List.Sublist.length_le hsub).trans hw)

private theorem contDiffOn_npow {d : ℕ} {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (q : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => f y ^ q) U := by
  induction q with
  | zero =>
    have hfun : (fun y : ComplexSpace d => f y ^ 0) = fun _ => (1 : ℂ) := by
      funext y
      simp
    rw [hfun]
    exact contDiffOn_const
  | succ q ih =>
    have hfun : (fun y => f y ^ (q + 1)) = fun y => f y ^ q * f y := by
      funext y
      rw [pow_succ]
    rw [hfun]
    exact ih.mul hf

private theorem jetBound_npow {d : ℕ} {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : ComplexSpace d} (hx : x ∈ U)
    {N : ℕ} {K M s : ℝ} (hK : 0 ≤ K)
    (hJ : JetBound f x N (K * Real.exp (-M * s))) (q : ℕ) :
    JetBound (fun y => f y ^ q) x N
      (((2 : ℝ) ^ N * K) ^ q * Real.exp (-((q : ℝ) * M) * s)) := by
  let Kbase : ℝ := (2 : ℝ) ^ N * K
  have hKbase : 0 ≤ Kbase := mul_nonneg (pow_nonneg (by linarith) _) hK
  induction q with
  | zero =>
    have hfun : (fun y : ComplexSpace d => f y ^ 0) = fun _ => (1 : ℂ) := by
      funext y
      simp
    rw [hfun]
    apply JetBound.mono ?_ (jetBound_const_val (1 : ℂ) x N)
    simp [norm_one, pow_zero, Real.exp_zero]
  | succ q ih =>
    have hfun : (fun y => f y ^ (q + 1)) = fun y => f y ^ q * f y := by
      funext y
      rw [pow_succ]
    rw [hfun]
    intro word hw
    have hprod := independentJet_product_exponential_bound hU (contDiffOn_npow hf q) hf word hx
      (pow_nonneg hKbase q) hK (fun w hsub => jetBound_sublists ih hw hsub)
      (fun w hsub => jetBound_sublists hJ hw hsub)
    have hlen : (2 : ℝ) ^ word.length ≤ (2 : ℝ) ^ N :=
      pow_le_pow_right₀ (by linarith) hw
    have hexp : -((q : ℝ) * M + M) * s = -(((q : ℝ) + 1) * M) * s := by ring
    have hcoef : (2 : ℝ) ^ word.length * (Kbase ^ q) * K ≤ Kbase ^ (q + 1) := by
      have h1 : (2 : ℝ) ^ word.length * (Kbase ^ q) * K ≤ (2 : ℝ) ^ N * (Kbase ^ q) * K :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlen (pow_nonneg hKbase q)) hK
      have h2 : (2 : ℝ) ^ N * (Kbase ^ q) * K = Kbase ^ (q + 1) := by
        rw [pow_succ, show Kbase = (2 : ℝ) ^ N * K from rfl]
        ring
      exact h1.trans (le_of_eq h2)
    have hcast : (((q : ℝ) + 1) * M) = ((q + 1 : ℕ) : ℝ) * M := by
      push_cast
      ring
    calc
      ‖complexIndependentJet word (fun y => f y ^ q * f y) x‖
          ≤ (2 : ℝ) ^ word.length * (Kbase ^ q) * K *
              Real.exp (-((q : ℝ) * M + M) * s) := hprod
      _ = (2 : ℝ) ^ word.length * (Kbase ^ q) * K *
              Real.exp (-(((q : ℝ) + 1) * M) * s) := by rw [hexp]
      _ ≤ Kbase ^ (q + 1) * Real.exp (-(((q : ℝ) + 1) * M) * s) :=
            mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
      _ = ((2 : ℝ) ^ N * K) ^ (q + 1) * Real.exp (-(((q + 1 : ℕ) : ℝ) * M) * s) := by
            rw [hcast]

/-- Jets of `b^P X + ∑_{n<P} b^n s`, once `b` decays at rate `δord` and `s` at rate `gain`. -/
private theorem jetBound_geometric_tail {d : ℕ} {b X sfun : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b U)
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U) (hs : ContDiffOn ℝ (⊤ : ℕ∞) sfun U)
    {x : ComplexSpace d} (hx : x ∈ U) {N : ℕ} {Kb KX Ks δord L gain Y ρ : ℝ}
    (hKb : 0 ≤ Kb) (hKX : 0 ≤ KX) (hKs : 0 ≤ Ks) (hδord : 0 ≤ δord) (hY : 0 ≤ Y)
    (hJb : JetBound b x N (Kb * Real.exp (-δord * Y)))
    (hJX : JetBound X x N (KX * Real.exp (L * Y)))
    (hJs : JetBound sfun x N (Ks * Real.exp (-gain * Y)))
    (P : ℕ) (hρX : ρ ≤ (P : ℝ) * δord - L) (hρs : ρ ≤ gain) :
    JetBound (fun y => b y ^ P * X y + ∑ q ∈ Finset.range P, b y ^ q * sfun y) x N
      (((2 : ℝ) ^ N * ((2 : ℝ) ^ N * Kb) ^ P * KX +
          ∑ q ∈ Finset.range P, (2 : ℝ) ^ N * ((2 : ℝ) ^ N * Kb) ^ q * Ks) *
        Real.exp (-ρ * Y)) := by
  let Kbase : ℝ := (2 : ℝ) ^ N * Kb
  have hKbase : 0 ≤ Kbase := mul_nonneg (pow_nonneg (by linarith) _) hKb
  have hterm : ∀ q : ℕ, JetBound (fun y => b y ^ q * sfun y) x N
      ((2 : ℝ) ^ N * Kbase ^ q * Ks * Real.exp (-ρ * Y)) := by
    intro q
    have hpow := jetBound_npow hU hb hx hKb hJb q
    have hrate : -((q : ℝ) * δord) ≤ 0 := by
      have : 0 ≤ (q : ℝ) * δord := mul_nonneg (Nat.cast_nonneg _) hδord
      linarith
    have hweak := JetBound.mono (expRate_mono (pow_nonneg hKbase q) hrate hY) hpow
    have hzero : Kbase ^ q * Real.exp (0 * Y) =
        Kbase ^ q * Real.exp (-(0 : ℝ) * Y) := by
      rw [zero_mul, neg_zero, zero_mul]
    rw [hzero] at hweak
    have hsmB := contDiffOn_npow hb q
    intro word hw
    have hprod := independentJet_product_exponential_bound hU hsmB hs word hx
      (pow_nonneg hKbase q) hKs (fun w hsub => jetBound_sublists hweak hw hsub)
      (fun w hsub => jetBound_sublists hJs hw hsub)
    have hlen : (2 : ℝ) ^ word.length ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by linarith) hw
    have hexp : -((0 : ℝ) + gain) * Y = -gain * Y := by ring
    have hcoef : (2 : ℝ) ^ word.length * (Kbase ^ q) * Ks ≤ (2 : ℝ) ^ N * Kbase ^ q * Ks :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlen (pow_nonneg hKbase q)) hKs
    have hraw : ‖complexIndependentJet word (fun y => b y ^ q * sfun y) x‖ ≤
        (2 : ℝ) ^ N * Kbase ^ q * Ks * Real.exp (-gain * Y) := by
      calc
        ‖complexIndependentJet word (fun y => b y ^ q * sfun y) x‖
            ≤ (2 : ℝ) ^ word.length * (Kbase ^ q) * Ks *
                Real.exp (-((0 : ℝ) + gain) * Y) := hprod
        _ = (2 : ℝ) ^ word.length * (Kbase ^ q) * Ks * Real.exp (-gain * Y) := by rw [hexp]
        _ ≤ (2 : ℝ) ^ N * Kbase ^ q * Ks * Real.exp (-gain * Y) :=
              mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    have hmon : (2 : ℝ) ^ N * Kbase ^ q * Ks * Real.exp (-gain * Y) ≤
        (2 : ℝ) ^ N * Kbase ^ q * Ks * Real.exp (-ρ * Y) :=
      expRate_mono (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hKbase q)) hKs)
        (by linarith) hY
    exact hraw.trans hmon
  have hsum : ∀ Q, JetBound (fun y => ∑ q ∈ Finset.range Q, b y ^ q * sfun y) x N
      ((∑ q ∈ Finset.range Q, (2 : ℝ) ^ N * Kbase ^ q * Ks) * Real.exp (-ρ * Y)) := by
    intro Q
    induction Q with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      simpa [zero_mul] using jetBound_zero_fun x N
    | succ Q ih =>
      have hfun : (fun y => ∑ q ∈ Finset.range (Q + 1), b y ^ q * sfun y) =
          fun y => (∑ q ∈ Finset.range Q, b y ^ q * sfun y) + b y ^ Q * sfun y := by
        funext y
        rw [Finset.sum_range_succ]
      rw [hfun]
      have hsmSum : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ q ∈ Finset.range Q, b y ^ q * sfun y) U := by
        apply ContDiffOn.sum
        intro q _hq
        exact (contDiffOn_npow hb q).mul hs
      have hsmTerm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => b y ^ Q * sfun y) U :=
        (contDiffOn_npow hb Q).mul hs
      have hadd := jetBound_add_bound hU hsmSum hsmTerm hx ih (hterm Q)
      apply JetBound.mono ?_ hadd
      rw [Finset.sum_range_succ, ← add_mul]
  have hXpow := jetBound_npow hU hb hx hKb hJb P
  have hsmPow := contDiffOn_npow hb P
  have hPX : JetBound (fun y => b y ^ P * X y) x N
      ((2 : ℝ) ^ N * Kbase ^ P * KX * Real.exp (-ρ * Y)) := by
    intro word hw
    have hprod := independentJet_remainder_times_raw_bound hU hsmPow hX word hx
      (pow_nonneg hKbase P) hKX (fun w hsub => jetBound_sublists hXpow hw hsub)
      (fun w hsub => jetBound_sublists hJX hw hsub)
    have hlen : (2 : ℝ) ^ word.length ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by linarith) hw
    have hcoef : (2 : ℝ) ^ word.length * (Kbase ^ P) * KX ≤ (2 : ℝ) ^ N * Kbase ^ P * KX :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlen (pow_nonneg hKbase P)) hKX
    have hraw : ‖complexIndependentJet word (fun y => b y ^ P * X y) x‖ ≤
        (2 : ℝ) ^ N * Kbase ^ P * KX * Real.exp (-((P : ℝ) * δord - L) * Y) := by
      calc
        ‖complexIndependentJet word (fun y => b y ^ P * X y) x‖
            ≤ (2 : ℝ) ^ word.length * (Kbase ^ P) * KX *
                Real.exp (-((P : ℝ) * δord - L) * Y) := hprod
        _ ≤ (2 : ℝ) ^ N * Kbase ^ P * KX *
                Real.exp (-((P : ℝ) * δord - L) * Y) :=
              mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    have hmon : (2 : ℝ) ^ N * Kbase ^ P * KX * Real.exp (-((P : ℝ) * δord - L) * Y) ≤
        (2 : ℝ) ^ N * Kbase ^ P * KX * Real.exp (-ρ * Y) :=
      expRate_mono (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hKbase P)) hKX)
        (neg_le_neg hρX) hY
    exact hraw.trans hmon
  have hfun : (fun y => b y ^ P * X y + ∑ q ∈ Finset.range P, b y ^ q * sfun y) =
      fun y => (∑ q ∈ Finset.range P, b y ^ q * sfun y) + b y ^ P * X y := by
    funext y
    ring
  rw [hfun]
  have hsmSum : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ q ∈ Finset.range P, b y ^ q * sfun y) U := by
    apply ContDiffOn.sum
    intro q _hq
    exact (contDiffOn_npow hb q).mul hs
  have hsmPX : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => b y ^ P * X y) U := hsmPow.mul hX
  have hadd := jetBound_add_bound hU hsmSum hsmPX hx (hsum P) hPX
  apply JetBound.mono ?_ hadd
  rw [← add_mul, add_comm]

private theorem bandWeight_contDiffOn {sign : Bool} {lift : Tag} {x : ComplexSpace (n + k)}
    (ρ : RepresentativeAt (C.logarithm sign i i) lift x) (a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (bandWeight ρ a)
      ((C.logarithm sign i i).domain ρ.representative) := by
  unfold bandWeight
  exact (((contDiffOn_const (c := -(a : ℂ))).mul
      (((C.logarithm sign i i).smooth ρ.representative).cexp)).cexp)

private theorem approxDiff_contDiffOn {sign : Bool} {g : ComplexSpace (n + k) → ℂ}
    {U : Set (ComplexSpace (n + k))} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    {liftL liftC : Tag} {x : ComplexSpace (n + k)}
    (ρ : RepresentativeAt (C.logarithm sign i i) liftL x) {T : Finset ℝ}
    (f : ∀ a, a ∈ T → LiftedFunction Tag (n + k))
    (r : ∀ a, (ha : a ∈ T) → RepresentativeAt (f a ha) liftC x)
    {D : Set (ComplexSpace (n + k))} (hDU : D ⊆ U)
    (hDlog : D ⊆ (C.logarithm sign i i).domain ρ.representative)
    (hDcoef : ∀ a (ha : a ∈ T), D ⊆ (f a ha).domain (r a ha).representative) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => g y - ∑ c' ∈ T.attach,
        bandWeight ρ c'.1 y * (f c'.1 c'.2).value (r c'.1 c'.2).representative y) D := by
  have hterm : ∀ c' ∈ T.attach, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => bandWeight ρ c'.1 y * (f c'.1 c'.2).value (r c'.1 c'.2).representative y) D := by
    intro c' _
    exact ((bandWeight_contDiffOn ρ c'.1).mono hDlog).mul
      (((f c'.1 c'.2).smooth (r c'.1 c'.2).representative).mono (hDcoef c'.1 c'.2))
  exact (hg.mono hDU).sub (ContDiffOn.sum hterm)

/- Proof sketch. Near each point `X - ∑_{n<P} b^n a = b^P X + ∑_{n<P} b^n r` (telescoping from
`X - b X = a + r`), `P = sB.solveTerms hB L c`. `b` is small: its jets are at most a constant
times `e^{-(min c δ_B - η)Y}` (`approx` of `b` at the cutoff `min c δ_B`, `δ_B` the chosen
lower bound of the support of `sB`; `η < min c δ_B`), so `b^P X` is at most a constant times `e^{(L - P(min c δ_B - η))Y}`, below
`e^{-(c - (P+1)η - δ)Y}` since `P min c δ_B > c + L` (compare `linearSystem_precision_remainder`,
PacketCalculus/Pending/LinearSystemPrecision.lean), and `∑_{n<P} b^n r` is at most a constant
times `e^{-(c-η)Y}`. `∑_{n<P} b^n a` approximates `∑_{n<P} (pow sB n).mul sA` with loss
`(P+1)η + δ/2` (`BandApprox.mul` with `B` and `hNW` repeatedly and `add`), and that finite sum agrees below `c`
with `sA.mul (sB.geom hB)` (the powers `n ≥ P` have support above `P δ_B > c`;
`BandApprox.congr`). Smoothness of `X` near the point is a hypothesis.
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
set_option maxHeartbeats 4000000 in
/-- A solution of `X - b X = a + r` with `b` of positive order, `a` approximated, `r`
small at the maximal cutoff and `X` of at most exponential growth, is approximated by
`a` times the geometric series of `b`. At the chosen solve depth, use only the estimates for the finite
geometric polynomial and the geometric series multiplying the same input.
Source: 04-calculus.tex:369–385,407–429. -/
theorem bandApprox_linear_solve {X a₀ b₀ r₀ : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {sA sB : TailSeries C D i hi} (hB : sB.Positive) {N : ℕ} {η δ L c : ℝ}
    (ha : BandApprox A E a₀ sA N η c) (hb : BandApprox A E b₀ sB N η c)
    (B : DifferentiatedPacketBounds A E)
    (hNW : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ W.derivatives)
    (hη : 0 ≤ η) (hδ : 0 < δ) (hL : 0 ≤ L) (hηc : η < c) (hηs : η < (sB.exists_lower hB).choose)
    (hX : FringeBound A E i X N L)
    (hXs : ∀ a sign z, z ∈ bandFringe A E a sign i →
      ∃ U : Set (ComplexSpace (n + k)), IsOpen U ∧ (A.test a).input z ∈ U ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (X a sign z) U)
    (hr : FringeBound A E i r₀ N (-(c - η)))
    (heq : ∀ a sign z, z ∈ bandFringe A E a sign i →
      ∀ᶠ y in nhds ((A.test a).input z),
        X a sign z y - b₀ a sign z y * X a sign z y = a₀ a sign z y + r₀ a sign z y)
    (pay : ∀ n, sB.PowerControl n)
    (full : sA.ProductControl (sB.geom hB pay))
    (finite : sA.ProductControl (TailSeries.listSum C D i hi
      ((List.range (sB.solveTerms hB L c)).map (fun n => sB.pow n (pay n))))) :
    BandApprox A E X (sA.mul (sB.geom hB pay) full) N ((sB.solveTerms hB L c + 1) * η + δ) c := by
  have hc : 0 < c := lt_of_le_of_lt hη hηc
  set δB : ℝ := (sB.exists_lower hB).choose
  set κ : ℝ := min c δB
  set P : ℕ := sB.solveTerms hB L c
  have hδB := (sB.exists_lower hB).choose_spec
  have hκ : 0 < κ := lt_min hc hδB.1
  have hηκ : η < κ := lt_min hηc hηs
  have hbudget := solve_budget hB hc hL
  have hbudget' : c + L < (P : ℝ) * κ := hbudget
  set δ1 : ℝ := δ / (2 * ((P : ℝ) + 1))
  have hP1 : (0 : ℝ) < (P : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg P) one_pos
  have hδ1 : 0 < δ1 := div_pos hδ (mul_pos two_pos hP1)
  set ηPow : ℝ := (P : ℝ) * (η + δ1)
  set ηFin : ℝ := η + ηPow + δ1
  set ηT : ℝ := (P + 1) * η + δ
  set δord : ℝ := κ - η
  set gain : ℝ := c - η
  have hδord : 0 < δord := sub_pos.mpr hηκ
  have hgain : 0 < gain := sub_pos.mpr hηc
  have hhalf : ((P : ℝ) + 1) * δ1 = δ / 2 := by
    have hc1 : ((P : ℝ) + 1) ≠ 0 := ne_of_gt hP1
    dsimp [δ1]
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm ((P : ℝ) + 1) δ, mul_inv_rev (2 : ℝ) ((P : ℝ) + 1),
      mul_assoc, ← mul_assoc ((P : ℝ) + 1) (((P : ℝ) + 1)⁻¹), mul_inv_cancel₀ hc1, one_mul,
      ← div_eq_mul_inv]
  have hcoe : ((P : ℝ) + 1) * η = (P + 1) * η := by
    push_cast
    rfl
  have hηFin : ηFin ≤ ηT := by
    have hsum : ηFin = ((P : ℝ) + 1) * η + ((P : ℝ) + 1) * δ1 := by
      dsimp [ηFin, ηPow]
      ring
    rw [hsum, hhalf, hcoe]
    linarith [hδ.le]
  have hns : ∀ q ∈ List.range P, (q : ℝ) * (η + δ1) ≤ ηPow := by
    intro q hq
    have hqle : (q : ℝ) ≤ (P : ℝ) := by
      exact_mod_cast Nat.le_of_lt (List.mem_range.mp hq)
    exact mul_le_mul_of_nonneg_right hqle (add_nonneg hη hδ1.le)
  have hSum := approx_pow_list pay hb B hNW hη hδ1 hc (List.range P) hns
  have hηPow : 0 ≤ ηPow := mul_nonneg (Nat.cast_nonneg _) (add_nonneg hη hδ1.le)
  have hMul := BandApprox.mul ha hSum B hNW hη hηPow hδ1 hc.le finite
  have hfun :
      (fun a sign z y => a₀ a sign z y *
          (((List.range P).map fun q => (b₀ a sign z y) ^ q).foldr (· + ·) 0)) =
        fun a sign z y => ∑ q ∈ Finset.range P, (b₀ a sign z y) ^ q * a₀ a sign z y := by
    funext a sign z y
    rw [map_range_foldr_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro q _hq
    ring
  rw [hfun] at hMul
  have htrunc := coefAgree_pow_trunc pay hB hc hL
  have hseries := coefAgree_mul_right (s := sA) htrunc finite full
  have hCong := BandApprox.congr hMul (fun _ _ _ _ => EventuallyEq.rfl) hseries
  have hMono := bandApprox_loss_mono hCong le_rfl hηFin le_rfl
  refine ⟨hXs, hMono.reps, hMono.coef_growth, ?_⟩
  intro c₀ hc₀
  have hρX : c₀ - ηT ≤ (P : ℝ) * δord - L := by
    dsimp [ηT, δord]
    linarith [hbudget', hcoe, hδ.le, hη]
  have hρs : c₀ - ηT ≤ gain := by
    dsimp [ηT, gain]
    have hnn : 0 ≤ ((P : ℝ) + 1) * η :=
      mul_nonneg (add_nonneg (Nat.cast_nonneg P) zero_le_one) hη
    linarith [hδ.le, hnn]
  obtain ⟨Kfin, Hfin, hFamFin, happFin⟩ := hMono.approx c₀ hc₀
  obtain ⟨KX0, HX, hFamX, hJetX⟩ := hX
  obtain ⟨Kr0, Hr, hFamR, hJetR⟩ := hr
  obtain ⟨Kb0, Hb, hFamB, hJetB⟩ := hb.approx κ (min_le_left _ _)
  have hempty : sB.terms κ = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨hs, hlt⟩ := (TailSeries.mem_terms sB κ t).mp ht
    linarith [hδB.2 t hs, min_le_right c δB]
  let Kb : ℝ := max Kb0 0
  let KX : ℝ := max KX0 0
  let Ks : ℝ := max Kr0 0
  let Ktail : ℝ :=
    (2 : ℝ) ^ N * ((2 : ℝ) ^ N * Kb) ^ P * KX +
      ∑ q ∈ Finset.range P, (2 : ℝ) ^ N * ((2 : ℝ) ^ N * Kb) ^ q * Ks
  let Ktot : ℝ := Ktail + max Kfin 0
  let Hθ : RateThreshold m :=
    ⟨Hb.comparisons ++ HX.comparisons ++ Hr.comparisons ++ Hfin.comparisons⟩
  have hFam : FamilyThreshold A Hθ := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · exact hFamB e he
        · exact hFamX e he
      · exact hFamR e he
    · exact hFamFin e he
  refine ⟨Ktot, Hθ, hFam, ?_⟩
  intro a sign z hz hready ρ reps
  have hreadyB : Hb.Ready (A.test a).path z.re :=
    fun e he => hready e (List.mem_append.mpr <| Or.inl <| List.mem_append.mpr <|
      Or.inl <| List.mem_append.mpr <| Or.inl he)
  have hreadyX : HX.Ready (A.test a).path z.re :=
    fun e he => hready e (List.mem_append.mpr <| Or.inl <| List.mem_append.mpr <|
      Or.inl <| List.mem_append.mpr <| Or.inr he)
  have hreadyR : Hr.Ready (A.test a).path z.re :=
    fun e he => hready e (List.mem_append.mpr <| Or.inl <| List.mem_append.mpr <| Or.inr he)
  have hreadyF : Hfin.Ready (A.test a).path z.re :=
    fun e he => hready e (List.mem_append.mpr <| Or.inr he)
  let x0 : ComplexSpace (n + k) := (A.test a).input z
  let Y : ℝ := (((A.test a).geometry.determination sign i).scale i z).re
  have hY : 0 ≤ Y := (fringe_scale_re_pos hz).le
  obtain ⟨Ux, hUxO, hxX, hsmX⟩ := hXs a sign z hz
  obtain ⟨Ub, hUbO, hxB, hsmBraw⟩ := hb.smooth a sign z hz
  obtain ⟨Ua, hUaO, hxA, hsmAraw⟩ := ha.smooth a sign z hz
  obtain ⟨Ug, hUgO, hxG, hsmGraw⟩ := hMono.smooth a sign z hz
  let Uabc : Set (ComplexSpace (n + k)) := (Ux ∩ Ub) ∩ Ua
  have hUabc : IsOpen Uabc := (hUxO.inter hUbO).inter hUaO
  have hxabc : x0 ∈ Uabc := ⟨⟨hxX, hxB⟩, hxA⟩
  have hsmXv : ContDiffOn ℝ (⊤ : ℕ∞) (X a sign z) Uabc := hsmX.mono fun _ hy => hy.1.1
  have hsmBv : ContDiffOn ℝ (⊤ : ℕ∞) (b₀ a sign z) Uabc := hsmBraw.mono fun _ hy => hy.1.2
  have hsmAv : ContDiffOn ℝ (⊤ : ℕ∞) (a₀ a sign z) Uabc := hsmAraw.mono fun _ hy => hy.2
  let sfun : ComplexSpace (n + k) → ℂ :=
    fun y => X a sign z y - b₀ a sign z y * X a sign z y - a₀ a sign z y
  have hsms : ContDiffOn ℝ (⊤ : ℕ∞) sfun Uabc :=
    ((hsmXv.sub (hsmBv.mul hsmXv)).sub hsmAv)
  let breps : ∀ c' ∈ sB.terms κ, RepresentativeAt ((sB.coef c').fn sign)
      ((E a).lift sign ⟨i.val + 1, hi⟩) x0 :=
    fun _ hc' => False.elim (by simpa [hempty] using hc')
  have hbraw := hJetB a sign z hz hreadyB ρ breps
  have hbfun : (fun y => b₀ a sign z y - ∑ c' ∈ (sB.terms κ).attach,
      bandWeight ρ c'.1 y *
        (((sB.coef c'.1).fn sign).value (breps c'.1 c'.2).representative y)) =
      b₀ a sign z := by
    funext y
    rw [attach_sum_of_empty hempty]
    simp
  rw [hbfun] at hbraw
  have hJb : JetBound (b₀ a sign z) x0 N (Kb * Real.exp (-δord * Y)) :=
    JetBound.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) hbraw
  have hJXv : JetBound (X a sign z) x0 N (KX * Real.exp (L * Y)) :=
    JetBound.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      (hJetX a sign z hz hreadyX)
  have hexpR : (-(c - η)) * Y = -gain * Y := by
    simp [gain, neg_mul]
  have hJRv : JetBound (r₀ a sign z) x0 N (Ks * Real.exp (-gain * Y)) := by
    apply JetBound.mono _ (hJetR a sign z hz hreadyR)
    calc
      Kr0 * Real.exp ((-(c - η)) * Y) ≤ Ks * Real.exp ((-(c - η)) * Y) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ = Ks * Real.exp (-gain * Y) := by rw [hexpR]
  have hsfun_r : sfun =ᶠ[nhds x0] r₀ a sign z := by
    filter_upwards [heq a sign z hz] with y hy
    simp only [sfun]
    calc
      X a sign z y - b₀ a sign z y * X a sign z y - a₀ a sign z y
          = a₀ a sign z y + r₀ a sign z y - a₀ a sign z y := by rw [hy]
      _ = r₀ a sign z y := by ring
  have hJs : JetBound sfun x0 N (Ks * Real.exp (-gain * Y)) :=
    jetBound_of_eventuallyEq hsfun_r hJRv
  have htailJ := jetBound_geometric_tail hUabc hsmBv hsmXv hsms hxabc
    (le_max_right Kb0 0) (le_max_right KX0 0) (le_max_right Kr0 0) hδord.le hY hJb hJXv hJs P
    hρX hρs
  let T : Finset ℝ := (sA.mul (sB.geom hB pay) full).terms c₀
  let Dcoef : Set (ComplexSpace (n + k)) := ⋂ c' ∈ T.attach,
    (((sA.mul (sB.geom hB pay) full).coef c'.1).fn sign).domain (reps c'.1 c'.2).representative
  let Dlog : Set (ComplexSpace (n + k)) := (C.logarithm sign i i).domain ρ.representative
  let D : Set (ComplexSpace (n + k)) := (Uabc ∩ Ug) ∩ Dlog ∩ Dcoef
  have hDcoefO : IsOpen Dcoef :=
    isOpen_biInter_finset fun c' _ =>
      (((sA.mul (sB.geom hB pay) full).coef c'.1).fn sign).domain_open _
  have hDO : IsOpen D :=
    (((hUabc.inter hUgO).inter ((C.logarithm sign i i).domain_open ρ.representative)).inter hDcoefO)
  have hxD : x0 ∈ D := by
    refine ⟨⟨⟨hxabc, hxG⟩, ρ.contains⟩, ?_⟩
    exact mem_biInter fun c' _ => (reps c'.1 c'.2).contains
  have hDU : D ⊆ Uabc := fun _ hy => hy.1.1.1
  have hDg : D ⊆ Ug := fun _ hy => hy.1.1.2
  have hDlog : D ⊆ Dlog := fun _ hy => hy.1.2
  have hDcoef : ∀ t (ht : t ∈ T), D ⊆
      (((sA.mul (sB.geom hB pay) full).coef t).fn sign).domain (reps t ht).representative := by
    intro t ht
    have hc' : (⟨t, ht⟩ : {a // a ∈ T}) ∈ T.attach := Finset.mem_attach _ _
    intro y hy
    exact biInter_subset_of_mem (Finset.mem_coe.mpr hc') hy.2
  have hsmDiff := approxDiff_contDiffOn hsmGraw ρ
    (f := fun t _ => ((sA.mul (sB.geom hB pay) full).coef t).fn sign)
    (r := fun t ht => reps t ht) hDg hDlog hDcoef
  let tailfun : ComplexSpace (n + k) → ℂ :=
    fun y => (b₀ a sign z y) ^ P * X a sign z y +
      ∑ q ∈ Finset.range P, (b₀ a sign z y) ^ q * sfun y
  have hsmTailU : ContDiffOn ℝ (⊤ : ℕ∞) tailfun Uabc := by
    refine ((contDiffOn_npow hsmBv P).mul hsmXv).add ?_
    refine ContDiffOn.sum ?_
    intro q _hq
    exact (contDiffOn_npow hsmBv q).mul hsms
  have hsmTail : ContDiffOn ℝ (⊤ : ℕ∞) tailfun D := hsmTailU.mono hDU
  let gfun : ComplexSpace (n + k) → ℂ :=
    fun y => ∑ q ∈ Finset.range P, (b₀ a sign z y) ^ q * a₀ a sign z y
  have hXg : (fun y => X a sign z y - gfun y) =ᶠ[nhds x0] tailfun := by
    filter_upwards [heq a sign z hz] with y hy
    have hs : sfun y = r₀ a sign z y := by
      simp only [sfun]
      calc
        X a sign z y - b₀ a sign z y * X a sign z y - a₀ a sign z y
            = a₀ a sign z y + r₀ a sign z y - a₀ a sign z y := by rw [hy]
        _ = r₀ a sign z y := by ring
    have hneu := neumann_algebra P hy
    simp only [gfun, tailfun]
    rw [hneu]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro q _hq
    rw [← hs]
  let remfun : ComplexSpace (n + k) → ℂ :=
    fun y => ∑ c' ∈ T.attach, bandWeight ρ c'.1 y *
      (((sA.mul (sB.geom hB pay) full).coef c'.1).fn sign).value (reps c'.1 c'.2).representative y
  have hgoalEv : (fun y => X a sign z y - remfun y) =ᶠ[nhds x0]
      (fun y => tailfun y + (gfun y - remfun y)) := by
    filter_upwards [hXg] with y hy
    have hsplit : X a sign z y - remfun y =
        (X a sign z y - gfun y) + (gfun y - remfun y) := by ring
    rw [hsplit, hy]
  have hsmDiff' : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => gfun y - remfun y) D := hsmDiff
  have hfinJ := happFin a sign z hz hreadyF ρ reps
  have hfinMono : JetBound (fun y => gfun y - remfun y) x0 N
      (max Kfin 0 * Real.exp (-(c₀ - ηT) * Y)) := by
    have hraw : JetBound (fun y => gfun y - remfun y) x0 N
        (Kfin * Real.exp (-(c₀ - ηT) * Y)) := hfinJ
    exact JetBound.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) hraw
  have hadd := jetBound_add_bound hDO hsmTail hsmDiff' hxD htailJ hfinMono
  have hsumJ : JetBound (fun y => tailfun y + (gfun y - remfun y)) x0 N
      (Ktot * Real.exp (-(c₀ - ηT) * Y)) := by
    apply JetBound.mono _ hadd
    rw [← add_mul]
  exact jetBound_of_eventuallyEq hgoalEv hsumJ

end Hilbert16.OwningSymbols
