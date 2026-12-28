import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.JetBoundAdd
import Hilbert16.ExponentialMonomial.Pending.JetBoundConst
import Hilbert16.ExponentialMonomial.Pending.JetBoundMul
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.ScaleJets
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.PacketCalculus.AmbientJetProducts
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-!
# Products of band approximations

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Set Filter Classical
open scoped BigOperators Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}

private theorem rep_of_fn_eq {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g)
    {t : Tag} {x : ComplexSpace d} (r : RepresentativeAt f t x) :
    ∃ s : RepresentativeAt g t x,
      g.value s.representative = f.value r.representative := by
  subst h
  exact ⟨r, rfl⟩

private theorem nonempty_rep_fn_eq {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g)
    {t : Tag} {x : ComplexSpace d} (hf : Nonempty (RepresentativeAt f t x)) :
    Nonempty (RepresentativeAt g t x) := by
  obtain ⟨r⟩ := hf
  obtain ⟨s, _⟩ := rep_of_fn_eq h r
  exact ⟨s⟩

private theorem rep_liftedConstant {d : ℕ} (c0 : ℂ) (t : Tag) (x : ComplexSpace d) :
    Nonempty (RepresentativeAt (liftedConstant Tag d c0) t x) :=
  ⟨⟨t, Set.mem_univ x, rfl⟩⟩

private theorem rep_liftedAdd {d : ℕ} {F G : LiftedFunction Tag d} {t : Tag}
    {x : ComplexSpace d} (rF : RepresentativeAt F t x) (rG : RepresentativeAt G t x) :
    Nonempty (RepresentativeAt (liftedAdd F G) t x) :=
  ⟨⟨⟨t, rF.representative, rG.representative, rF.same_lift, rG.same_lift⟩,
    ⟨rF.contains, rG.contains⟩, rfl⟩⟩

private theorem rep_liftedMul {d : ℕ} {F G : LiftedFunction Tag d} {t : Tag}
    {x : ComplexSpace d} (rF : RepresentativeAt F t x) (rG : RepresentativeAt G t x) :
    Nonempty (RepresentativeAt (liftedMul F G) t x) :=
  ⟨⟨⟨t, rF.representative, rG.representative, rF.same_lift, rG.same_lift⟩,
    ⟨rF.contains, rG.contains⟩, rfl⟩⟩

private theorem coefTail_add_fn {p : Fin m} {π : Space p.val} (x y : CoefTail C D p π) :
    (x.add y).fn = fun sign => liftedAdd (x.fn sign) (y.fn sign) := rfl

private theorem coefTail_mul_fn {p : Fin m} {π π' : Space p.val}
    (x : CoefTail C D p π) (y : CoefTail C D p π')
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (control : IndependentDerivatives.TailProductControl x.tail y.tail) :
    (x.mul y hπ hπ' control).fn = fun sign => liftedMul (x.fn sign) (y.fn sign) := rfl

private theorem coefTail_zero_fn {p : Fin m} {π : Space p.val} :
    (CoefTail.zero C D p π).fn = fun _ => liftedConstant Tag (n + k) 0 := rfl

private theorem coefTail_sum_fn {p : Fin m} {π : Space p.val}
    (xs : List (CoefTail C D p π)) (sign : Bool) :
    (CoefTail.sum xs).fn sign =
      ((xs.map fun z => z.fn sign).foldr liftedAdd (liftedConstant Tag (n + k) 0)) := by
  induction xs with
  | nil =>
    simp [CoefTail.sum, coefTail_zero_fn]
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

private theorem pair_of_list {s₁ s₂ : TailSeries C D i hi} {a : ℝ} {q : ℝ × ℝ}
    (hq : q ∈ (TailSeries.pairs_finite s₁ s₂ a).toFinset.toList) :
    q.1 ∈ s₁.support ∧ q.2 ∈ s₂.support ∧ q.1 + q.2 = a := by
  have hfin : q ∈ (TailSeries.pairs_finite s₁ s₂ a).toFinset :=
    (Finset.mem_toList).1 hq
  have hset : q ∈ TailSeries.pairs s₁ s₂ a :=
    (Set.Finite.mem_toFinset (TailSeries.pairs_finite s₁ s₂ a)).1 hfin
  simpa [TailSeries.pairs] using hset

private theorem pair_exponents_lt {s₁ s₂ : TailSeries C D i hi} {a c₀ : ℝ}
    (hc₀ : a < c₀) {q : ℝ × ℝ}
    (hq : q.1 ∈ s₁.support ∧ q.2 ∈ s₂.support ∧ q.1 + q.2 = a) :
    q.1 < c₀ ∧ q.2 < c₀ := by
  constructor
  · linarith [s₂.nonneg q.2 hq.2.1, hq.2.2]
  · linarith [s₁.nonneg q.1 hq.1, hq.2.2]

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
  unfold pairLift
  rfl

private theorem jetBound_of_liftedMul {d : ℕ} {F G : LiftedFunction Tag d} {t : Tag}
    {x : ComplexSpace d} {N : ℕ} {A B : ℝ}
    (hF : ∀ r : RepresentativeAt F t x, JetBound (F.value r.representative) x N A)
    (hG : ∀ r : RepresentativeAt G t x, JetBound (G.value r.representative) x N B)
    (r : RepresentativeAt (liftedMul F G) t x) :
    JetBound ((liftedMul F G).value r.representative) x N ((2 : ℝ) ^ N * A * B) := by
  exact jetBound_mul ((liftedMul F G).domain_open r.representative)
    ((F.smooth r.representative.repF).mono Set.inter_subset_left)
    ((G.smooth r.representative.repG).mono Set.inter_subset_right)
    r.contains
    (hF ⟨r.representative.repF, r.contains.1, r.representative.coherentF.trans r.same_lift⟩)
    (hG ⟨r.representative.repG, r.contains.2, r.representative.coherentG.trans r.same_lift⟩)

private theorem jetBound_of_liftedAdd {d : ℕ} {F G : LiftedFunction Tag d} {t : Tag}
    {x : ComplexSpace d} {N : ℕ} {A B : ℝ}
    (hF : ∀ r : RepresentativeAt F t x, JetBound (F.value r.representative) x N A)
    (hG : ∀ r : RepresentativeAt G t x, JetBound (G.value r.representative) x N B)
    (r : RepresentativeAt (liftedAdd F G) t x) :
    JetBound ((liftedAdd F G).value r.representative) x N (A + B) := by
  exact jetBound_add ((liftedAdd F G).domain_open r.representative)
    ((F.smooth r.representative.repF).mono Set.inter_subset_left)
    ((G.smooth r.representative.repG).mono Set.inter_subset_right)
    r.contains
    (hF ⟨r.representative.repF, r.contains.1, r.representative.coherentF.trans r.same_lift⟩)
    (hG ⟨r.representative.repG, r.contains.2, r.representative.coherentG.trans r.same_lift⟩)

private theorem jetBound_of_liftedConstant {d : ℕ} (c0 : ℂ) (t : Tag) (x : ComplexSpace d)
    (N : ℕ) (r : RepresentativeAt (liftedConstant Tag d c0) t x) :
    JetBound ((liftedConstant Tag d c0).value r.representative) x N ‖c0‖ :=
  jetBound_const c0 x N

private def growthConst
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) (a : ℝ) (ha : a ∈ s.support) (hlt : a < cmax) : ℝ :=
  (h.coef_growth a ha hlt).choose

private def growthThreshold
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) (a : ℝ) (ha : a ∈ s.support) (hlt : a < cmax) :
    RateThreshold m :=
  (h.coef_growth a ha hlt).choose_spec.choose

private theorem growthThreshold_family
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) (a : ℝ) (ha : a ∈ s.support) (hlt : a < cmax) :
    FamilyThreshold A (growthThreshold h a ha hlt) :=
  (h.coef_growth a ha hlt).choose_spec.choose_spec.1

private def emptyThreshold : RateThreshold m := ⟨[]⟩

private theorem emptyThreshold_family : FamilyThreshold A emptyThreshold := by
  intro e he
  simp [emptyThreshold] at he

private theorem emptyThreshold_ready {P : FreePath F} {u : ℝ} : emptyThreshold.Ready P u := by
  intro e he
  simp [emptyThreshold] at he

private def exponentGrowth
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) (a : ℝ) : ℝ :=
  if ha : a ∈ s.support ∧ a < cmax then growthConst h a ha.1 ha.2 else 0

private def exponentThreshold
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) (a : ℝ) : RateThreshold m :=
  if ha : a ∈ s.support ∧ a < cmax then growthThreshold h a ha.1 ha.2 else emptyThreshold

private theorem exponentGrowth_eq
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) {a : ℝ} (ha : a ∈ s.support) (hlt : a < cmax) :
    exponentGrowth h a = (h.coef_growth a ha hlt).choose := by
  unfold exponentGrowth
  split_ifs with hcond
  · rfl
  · exact absurd (And.intro ha hlt) hcond

private theorem exponentThreshold_eq
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) {a : ℝ} (ha : a ∈ s.support) (hlt : a < cmax) :
    exponentThreshold h a = (h.coef_growth a ha hlt).choose_spec.choose := by
  unfold exponentThreshold
  split_ifs with hcond
  · rfl
  · exact absurd (And.intro ha hlt) hcond

private theorem exponentThreshold_family
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) (a : ℝ) :
    FamilyThreshold A (exponentThreshold h a) := by
  unfold exponentThreshold
  split_ifs with ha
  · exact growthThreshold_family h a ha.1 ha.2
  · exact emptyThreshold_family

private theorem exponentGrowth_jet
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) {a : ℝ} (ha : a ∈ s.support) (hlt : a < cmax)
    {mem : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E mem sign i)
    (hr : (exponentThreshold h a).Ready (A.test mem).path z.re)
    (r : RepresentativeAt ((s.coef a).fn sign) ((E mem).lift sign ⟨i.val + 1, hi⟩)
      ((A.test mem).input z)) :
    JetBound (((s.coef a).fn sign).value r.representative) ((A.test mem).input z) N
      (exponentGrowth h a * Real.exp (η *
        (((A.test mem).geometry.determination sign i).scale i z).re)) := by
  rw [exponentGrowth_eq h ha hlt]
  rw [exponentThreshold_eq h ha hlt] at hr
  exact (h.coef_growth a ha hlt).choose_spec.choose_spec.2 mem sign z hz hr r

private theorem fringe_scale_re_pos {mem : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E mem sign i) :
    0 < (((A.test mem).geometry.determination sign i).scale i z).re :=
  (A.test mem).geometry.scale_re_positive (le_refl i) hz.1.1

private theorem exponentGrowth_nonneg
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) {a : ℝ} (ha : a ∈ s.support) (hlt : a < cmax)
    {mem : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E mem sign i)
    (hr : (exponentThreshold h a).Ready (A.test mem).path z.re) :
    0 ≤ exponentGrowth h a := by
  obtain ⟨r⟩ := h.reps a ha hlt mem sign z hz
  have hnn := (exponentGrowth_jet h ha hlt hz hr r).nonneg
  exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 hnn

private def concatThreshold (Hs : List (RateThreshold m)) : RateThreshold m :=
  ⟨Hs.flatMap (·.comparisons)⟩

private theorem concatThreshold_family (Hs : List (RateThreshold m))
    (h : ∀ H ∈ Hs, FamilyThreshold A H) :
    FamilyThreshold A (concatThreshold Hs) := by
  intro e he
  obtain ⟨H, hH, he⟩ := List.mem_flatMap.mp he
  exact h H hH e he

private theorem concatThreshold_ready (Hs : List (RateThreshold m)) {P : FreePath F} {u : ℝ}
    (h : (concatThreshold Hs).Ready P u) {H : RateThreshold m} (hH : H ∈ Hs) :
    H.Ready P u := by
  intro e he
  exact h e (List.mem_flatMap.mpr ⟨H, hH, he⟩)

private def pairTermConst
    {g₁ g₂ : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s₁ s₂ : TailSeries C D i hi} {N : ℕ} {η₁ η₂ c : ℝ}
    (h₁ : BandApprox A E g₁ s₁ N η₁ c) (h₂ : BandApprox A E g₂ s₂ N η₂ c) (q : ℝ × ℝ) : ℝ :=
  (2 : ℝ) ^ N * exponentGrowth h₁ q.1 * exponentGrowth h₂ q.2

private def productPairs (s₁ s₂ : TailSeries C D i hi) (a : ℝ) : List (ℝ × ℝ) :=
  (TailSeries.pairs_finite s₁ s₂ a).toFinset.toList

private def productGrowthConst
    {g₁ g₂ : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s₁ s₂ : TailSeries C D i hi} {N : ℕ} {η₁ η₂ c : ℝ}
    (h₁ : BandApprox A E g₁ s₁ N η₁ c) (h₂ : BandApprox A E g₂ s₂ N η₂ c) (a : ℝ) : ℝ :=
  ((productPairs s₁ s₂ a).map (pairTermConst h₁ h₂)).sum

private def productGrowthThreshold
    {g₁ g₂ : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s₁ s₂ : TailSeries C D i hi} {N : ℕ} {η₁ η₂ c : ℝ}
    (h₁ : BandApprox A E g₁ s₁ N η₁ c) (h₂ : BandApprox A E g₂ s₂ N η₂ c) (a : ℝ) :
    RateThreshold m :=
  concatThreshold (((productPairs s₁ s₂ a).flatMap fun q =>
    [exponentThreshold h₁ q.1, exponentThreshold h₂ q.2]))

private theorem productGrowthThreshold_family
    {g₁ g₂ : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s₁ s₂ : TailSeries C D i hi} {N : ℕ} {η₁ η₂ c : ℝ}
    (h₁ : BandApprox A E g₁ s₁ N η₁ c) (h₂ : BandApprox A E g₂ s₂ N η₂ c) (a : ℝ) :
    FamilyThreshold A (productGrowthThreshold h₁ h₂ a) := by
  refine concatThreshold_family _ ?_
  intro H hH
  obtain ⟨q, _, hH⟩ := List.mem_flatMap.mp hH
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hH
  rcases hH with rfl | rfl
  · exact exponentThreshold_family h₁ q.1
  · exact exponentThreshold_family h₂ q.2

private theorem sum_nonneg_list {l : List ℝ} (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons]
    exact add_nonneg (h a List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem productGrowth_nonneg
    {g₁ g₂ : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s₁ s₂ : TailSeries C D i hi} {N : ℕ} {η₁ η₂ c : ℝ}
    (h₁ : BandApprox A E g₁ s₁ N η₁ c) (h₂ : BandApprox A E g₂ s₂ N η₂ c) (a : ℝ)
    (hlt : a < c) {mem : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E mem sign i)
    (hr : (productGrowthThreshold h₁ h₂ a).Ready (A.test mem).path z.re) :
    0 ≤ productGrowthConst h₁ h₂ a := by
  unfold productGrowthConst
  refine sum_nonneg_list ?_
  intro t ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
  have hp := pair_of_list (by simpa [productPairs] using hq)
  have hltq := pair_exponents_lt hlt hp
  have hr1 : (exponentThreshold h₁ q.1).Ready (A.test mem).path z.re :=
    concatThreshold_ready _ hr (List.mem_flatMap.mpr ⟨q, hq, List.mem_cons_self⟩)
  have hr2 : (exponentThreshold h₂ q.2).Ready (A.test mem).path z.re :=
    concatThreshold_ready _ hr
      (List.mem_flatMap.mpr ⟨q, hq, List.mem_cons_of_mem (exponentThreshold h₁ q.1) List.mem_cons_self⟩)
  have h1nn := exponentGrowth_nonneg h₁ hp.1 hltq.1 hz hr1
  have h2nn := exponentGrowth_nonneg h₂ hp.2.1 hltq.2 hz hr2
  exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N) h1nn) h2nn

private theorem mul_growth_combine (a b η₁ η₂ Y : ℝ) (N : ℕ) :
    (2 : ℝ) ^ N * (a * Real.exp (η₁ * Y)) * (b * Real.exp (η₂ * Y)) =
      ((2 : ℝ) ^ N * a * b) * Real.exp ((η₁ + η₂) * Y) := by
  calc
    (2 : ℝ) ^ N * (a * Real.exp (η₁ * Y)) * (b * Real.exp (η₂ * Y))
        = (2 : ℝ) ^ N * a * b * (Real.exp (η₁ * Y) * Real.exp (η₂ * Y)) := by ring
    _ = (2 : ℝ) ^ N * a * b * Real.exp (η₁ * Y + η₂ * Y) := by rw [← Real.exp_add]
    _ = (2 : ℝ) ^ N * a * b * Real.exp ((η₁ + η₂) * Y) := by rw [← add_mul]

private theorem jetBound_pairLift
    {g₁ g₂ : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s₁ s₂ : TailSeries C D i hi} {N : ℕ} {η₁ η₂ c : ℝ}
    (h₁ : BandApprox A E g₁ s₁ N η₁ c) (h₂ : BandApprox A E g₂ s₂ N η₂ c)
    {q : ℝ × ℝ} (hs1 : q.1 ∈ s₁.support) (hlt1 : q.1 < c)
    (hs2 : q.2 ∈ s₂.support) (hlt2 : q.2 < c)
    {mem : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E mem sign i)
    (hr1 : (exponentThreshold h₁ q.1).Ready (A.test mem).path z.re)
    (hr2 : (exponentThreshold h₂ q.2).Ready (A.test mem).path z.re)
    (r : RepresentativeAt (pairLift s₁ s₂ sign q) ((E mem).lift sign ⟨i.val + 1, hi⟩)
      ((A.test mem).input z)) :
    JetBound ((pairLift s₁ s₂ sign q).value r.representative) ((A.test mem).input z) N
      (pairTermConst h₁ h₂ q * Real.exp ((η₁ + η₂) *
        (((A.test mem).geometry.determination sign i).scale i z).re)) := by
  let Y := (((A.test mem).geometry.determination sign i).scale i z).re
  have hF : ∀ rF : RepresentativeAt ((s₁.coef q.1).fn sign) ((E mem).lift sign ⟨i.val + 1, hi⟩)
      ((A.test mem).input z),
      JetBound (((s₁.coef q.1).fn sign).value rF.representative) ((A.test mem).input z) N
        (exponentGrowth h₁ q.1 * Real.exp (η₁ * Y)) :=
    fun rF => exponentGrowth_jet h₁ hs1 hlt1 hz hr1 rF
  have hG : ∀ rG : RepresentativeAt ((s₂.coef q.2).fn sign) ((E mem).lift sign ⟨i.val + 1, hi⟩)
      ((A.test mem).input z),
      JetBound (((s₂.coef q.2).fn sign).value rG.representative) ((A.test mem).input z) N
        (exponentGrowth h₂ q.2 * Real.exp (η₂ * Y)) :=
    fun rG => exponentGrowth_jet h₂ hs2 hlt2 hz hr2 rG
  have hmul := jetBound_of_liftedMul hF hG (by simpa [pairLift] using r)
  refine hmul.mono (le_of_eq ?_)
  simpa [pairTermConst, Y] using
    mul_growth_combine (exponentGrowth h₁ q.1) (exponentGrowth h₂ q.2) η₁ η₂ Y N

private theorem jetBound_pairFold
    {g₁ g₂ : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s₁ s₂ : TailSeries C D i hi} {N : ℕ} {η₁ η₂ c : ℝ}
    (h₁ : BandApprox A E g₁ s₁ N η₁ c) (h₂ : BandApprox A E g₂ s₂ N η₂ c)
    (ps : List (ℝ × ℝ))
    (hok : ∀ q ∈ ps, q.1 ∈ s₁.support ∧ q.1 < c ∧ q.2 ∈ s₂.support ∧ q.2 < c)
    {mem : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E mem sign i)
    (hr : ∀ q ∈ ps, (exponentThreshold h₁ q.1).Ready (A.test mem).path z.re ∧
      (exponentThreshold h₂ q.2).Ready (A.test mem).path z.re)
    (r : RepresentativeAt (pairFold s₁ s₂ sign ps) ((E mem).lift sign ⟨i.val + 1, hi⟩)
      ((A.test mem).input z)) :
    JetBound ((pairFold s₁ s₂ sign ps).value r.representative) ((A.test mem).input z) N
      (((ps.map (pairTermConst h₁ h₂)).sum) * Real.exp ((η₁ + η₂) *
        (((A.test mem).geometry.determination sign i).scale i z).re)) := by
  let t := (E mem).lift sign ⟨i.val + 1, hi⟩
  let x := (A.test mem).input z
  let Y := (((A.test mem).geometry.determination sign i).scale i z).re
  induction ps with
  | nil =>
    have hfn := pairFold_nil s₁ s₂ sign
    obtain ⟨s, hs⟩ := rep_of_fn_eq hfn r
    rw [← hs]
    have h0 := jetBound_of_liftedConstant (0 : ℂ) t x N s
    rw [norm_zero] at h0
    refine h0.mono ?_
    simp [List.map_nil, List.sum_nil, zero_mul]
  | cons q ps ih =>
    have hfn := pairFold_cons s₁ s₂ sign q ps
    obtain ⟨s, hs⟩ := rep_of_fn_eq hfn r
    rw [← hs]
    rcases hok q (List.mem_cons_self) with ⟨hs1, hlt1, hs2, hlt2⟩
    have hrq := hr q (List.mem_cons_self)
    have hleft : ∀ rM : RepresentativeAt (pairLift s₁ s₂ sign q) t x,
        JetBound ((pairLift s₁ s₂ sign q).value rM.representative) x N
          (pairTermConst h₁ h₂ q * Real.exp ((η₁ + η₂) * Y)) :=
      fun rM => jetBound_pairLift h₁ h₂ hs1 hlt1 hs2 hlt2 hz hrq.1 hrq.2 rM
    have hright : ∀ rR : RepresentativeAt (pairFold s₁ s₂ sign ps) t x,
        JetBound ((pairFold s₁ s₂ sign ps).value rR.representative) x N
          (((ps.map (pairTermConst h₁ h₂)).sum) * Real.exp ((η₁ + η₂) * Y)) :=
      fun rR => ih (fun p hp => hok p (List.mem_cons_of_mem q hp))
        (fun p hp => hr p (List.mem_cons_of_mem q hp)) rR
    refine (jetBound_of_liftedAdd hleft hright s).mono ?_
    have hsum :
        pairTermConst h₁ h₂ q * Real.exp ((η₁ + η₂) * Y) +
          ((ps.map (pairTermConst h₁ h₂)).sum) * Real.exp ((η₁ + η₂) * Y) =
        (((q :: ps).map (pairTermConst h₁ h₂)).sum) * Real.exp ((η₁ + η₂) * Y) := by
      simp only [List.map_cons, List.sum_cons, add_mul]
    exact le_of_eq hsum

private theorem rep_pairFold
    {g₁ g₂ : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s₁ s₂ : TailSeries C D i hi} {N : ℕ} {η₁ η₂ c : ℝ}
    (h₁ : BandApprox A E g₁ s₁ N η₁ c) (h₂ : BandApprox A E g₂ s₂ N η₂ c)
    (ps : List (ℝ × ℝ))
    (hok : ∀ q ∈ ps, q.1 ∈ s₁.support ∧ q.1 < c ∧ q.2 ∈ s₂.support ∧ q.2 < c)
    {mem : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E mem sign i) :
    Nonempty (RepresentativeAt (pairFold s₁ s₂ sign ps) ((E mem).lift sign ⟨i.val + 1, hi⟩)
      ((A.test mem).input z)) := by
  induction ps with
  | nil =>
    exact nonempty_rep_fn_eq (pairFold_nil s₁ s₂ sign).symm
      (rep_liftedConstant 0 ((E mem).lift sign ⟨i.val + 1, hi⟩) ((A.test mem).input z))
  | cons q ps ih =>
    rcases hok q (List.mem_cons_self) with ⟨hs1, hlt1, hs2, hlt2⟩
    obtain ⟨r₁⟩ := h₁.reps q.1 hs1 hlt1 mem sign z hz
    obtain ⟨r₂⟩ := h₂.reps q.2 hs2 hlt2 mem sign z hz
    obtain ⟨rm⟩ := rep_liftedMul r₁ r₂
    obtain ⟨rt⟩ := ih (fun p hp => hok p (List.mem_cons_of_mem q hp))
    have hm : Nonempty (RepresentativeAt (pairLift s₁ s₂ sign q)
        ((E mem).lift sign ⟨i.val + 1, hi⟩) ((A.test mem).input z)) := by
      simpa [pairLift] using ⟨rm⟩
    obtain ⟨rm⟩ := hm
    exact nonempty_rep_fn_eq (pairFold_cons s₁ s₂ sign q ps).symm (rep_liftedAdd rm rt)

private theorem mul_exp_add_loss {G η δ Y : ℝ} (hG : 0 ≤ G) (hδ : 0 < δ) (hY : 0 ≤ Y) :
    G * Real.exp (η * Y) ≤ G * Real.exp ((η + δ) * Y) := by
  have hle : η * Y ≤ (η + δ) * Y := by
    have hδY : 0 ≤ δ * Y := mul_nonneg hδ.le hY
    linarith
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hG

private theorem mul_smooth
    {g₁ g₂ : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s₁ s₂ : TailSeries C D i hi} {N : ℕ} {η₁ η₂ c : ℝ}
    (h₁ : BandApprox A E g₁ s₁ N η₁ c) (h₂ : BandApprox A E g₂ s₂ N η₂ c) :
    ∀ a sign z, z ∈ bandFringe A E a sign i →
      ∃ U : Set (ComplexSpace (n + k)), IsOpen U ∧ (A.test a).input z ∈ U ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y => g₁ a sign z y * g₂ a sign z y) U := by
  intro a sign z hz
  obtain ⟨U₁, hU₁, hx₁, hg₁⟩ := h₁.smooth a sign z hz
  obtain ⟨U₂, hU₂, hx₂, hg₂⟩ := h₂.smooth a sign z hz
  exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hx₁, hx₂⟩,
    (hg₁.mono Set.inter_subset_left).mul (hg₂.mono Set.inter_subset_right)⟩

private theorem mul_reps
    {g₁ g₂ : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s₁ s₂ : TailSeries C D i hi} {N : ℕ} {η₁ η₂ c : ℝ}
    (control : s₁.ProductControl s₂)
    (h₁ : BandApprox A E g₁ s₁ N η₁ c) (h₂ : BandApprox A E g₂ s₂ N η₂ c) :
    ∀ a ∈ (s₁.mul s₂ control).support, a < c → ∀ mem sign z,
      z ∈ bandFringe A E mem sign i →
        Nonempty (RepresentativeAt (((s₁.mul s₂ control).coef a).fn sign)
          ((E mem).lift sign ⟨i.val + 1, hi⟩) ((A.test mem).input z)) := by
  intro a ha hlt mem sign z hz
  clear ha
  have hok : ∀ q ∈ productPairs s₁ s₂ a,
      q.1 ∈ s₁.support ∧ q.1 < c ∧ q.2 ∈ s₂.support ∧ q.2 < c := by
    intro q hq
    have hp := pair_of_list (by simpa [productPairs] using hq)
    have hltq := pair_exponents_lt hlt hp
    exact ⟨hp.1, hltq.1, hp.2.1, hltq.2⟩
  obtain ⟨rf⟩ := rep_pairFold h₁ h₂ (productPairs s₁ s₂ a) hok hz
  obtain ⟨s, _⟩ := rep_of_fn_eq (mul_coef_fn s₁ s₂ control a sign).symm rf
  exact ⟨s⟩

private theorem mul_coef_growth
    {g₁ g₂ : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s₁ s₂ : TailSeries C D i hi} {N : ℕ} {η₁ η₂ δ c : ℝ}
    (control : s₁.ProductControl s₂)
    (h₁ : BandApprox A E g₁ s₁ N η₁ c) (h₂ : BandApprox A E g₂ s₂ N η₂ c)
    (hδ : 0 < δ) :
    ∀ a ∈ (s₁.mul s₂ control).support, a < c →
      ∃ (G : ℝ) (H : RateThreshold m), FamilyThreshold A H ∧
        ∀ mem sign z, z ∈ bandFringe A E mem sign i →
          H.Ready (A.test mem).path z.re →
          ∀ r : RepresentativeAt (((s₁.mul s₂ control).coef a).fn sign)
              ((E mem).lift sign ⟨i.val + 1, hi⟩) ((A.test mem).input z),
            JetBound ((((s₁.mul s₂ control).coef a).fn sign).value r.representative)
              ((A.test mem).input z) N
              (G * Real.exp ((η₁ + η₂ + δ) *
                (((A.test mem).geometry.determination sign i).scale i z).re)) := by
  intro a ha hlt
  clear ha
  refine ⟨productGrowthConst h₁ h₂ a, productGrowthThreshold h₁ h₂ a,
    productGrowthThreshold_family h₁ h₂ a, ?_⟩
  intro mem sign z hz hr r
  have hok : ∀ q ∈ productPairs s₁ s₂ a,
      q.1 ∈ s₁.support ∧ q.1 < c ∧ q.2 ∈ s₂.support ∧ q.2 < c := by
    intro q hq
    have hp := pair_of_list (by simpa [productPairs] using hq)
    have hltq := pair_exponents_lt hlt hp
    exact ⟨hp.1, hltq.1, hp.2.1, hltq.2⟩
  have hrAll : ∀ q ∈ productPairs s₁ s₂ a,
      (exponentThreshold h₁ q.1).Ready (A.test mem).path z.re ∧
        (exponentThreshold h₂ q.2).Ready (A.test mem).path z.re := by
    intro q hq
    refine ⟨?_, ?_⟩
    · exact concatThreshold_ready _ hr (List.mem_flatMap.mpr ⟨q, hq, List.mem_cons_self⟩)
    · exact concatThreshold_ready _ hr
        (List.mem_flatMap.mpr ⟨q, hq, List.mem_cons_of_mem (exponentThreshold h₁ q.1) List.mem_cons_self⟩)
  have hfn := mul_coef_fn s₁ s₂ control a sign
  obtain ⟨s, hs⟩ := rep_of_fn_eq hfn r
  rw [← hs]
  have hjet := jetBound_pairFold h₁ h₂ (productPairs s₁ s₂ a) hok hz hrAll s
  have hnn := productGrowth_nonneg h₁ h₂ a hlt hz hr
  have hY := (fringe_scale_re_pos hz).le
  exact JetBound.mono
    (mul_exp_add_loss (G := productGrowthConst h₁ h₂ a) (η := η₁ + η₂)
      (Y := (((A.test mem).geometry.determination sign i).scale i z).re) hnn hδ hY)
    hjet

private theorem JetBound.of_eventuallyEq {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {N : ℕ} {B : ℝ} (h : f =ᶠ[nhds x] g) (hf : JetBound f x N B) :
    JetBound g x N B := by
  intro w hw
  have hjet : complexIndependentJet w f x = complexIndependentJet w g x :=
    (Hilbert16.Blueprint.complexIndependentJet_eventuallyEq h w).self_of_nhds
  rw [← hjet]
  exact hf w hw

private theorem JetBound.of_eq {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {N : ℕ} {B : ℝ} (h : f = g) (hf : JetBound f x N B) :
    JetBound g x N B :=
  JetBound.of_eventuallyEq (EventuallyEq.of_eq h) hf

private theorem representative_value_eventuallyEq {d : ℕ} (g : LiftedFunction Tag d)
    {lift : Tag} {x : ComplexSpace d} (r s : RepresentativeAt g lift x) :
    g.value r.representative =ᶠ[nhds x] g.value s.representative := by
  filter_upwards [(g.domain_open r.representative).mem_nhds r.contains,
    (g.domain_open s.representative).mem_nhds s.contains] with y hyr hys
  exact g.overlap r.representative s.representative
    (r.same_lift.trans s.same_lift.symm) ⟨hyr, hys⟩

private theorem jetBound_sub {d : ℕ} {f g : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {x : ComplexSpace d} (hx : x ∈ U) {N : ℕ}
    {A B : ℝ} (hfA : JetBound f x N A) (hgB : JetBound g x N B) :
    JetBound (fun y => f y - g y) x N (A + B) := by
  intro w hw
  rw [independentJet_sub hU hf hg w hx]
  exact (norm_sub_le _ _).trans (add_le_add (hfA w hw) (hgB w hw))

private theorem jetBound_finset_sum {d : ℕ} {ι : Type*} {s : Finset ι}
    {A : ι → ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hA : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (A i) U) {x : ComplexSpace d} (hx : x ∈ U)
    {N : ℕ} {B : ι → ℝ} (hB : ∀ i ∈ s, JetBound (A i) x N (B i)) :
    JetBound (fun y => ∑ i ∈ s, A i y) x N (∑ i ∈ s, B i) := by
  intro w hw
  rw [independentJet_finset_sum hU hA w hx]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hB i hi w hw)

private theorem sum_fn_eventuallyEq {d : ℕ} {s : Finset ℝ} {f g : ℝ → ComplexSpace d → ℂ}
    {x : ComplexSpace d} (h : ∀ a ∈ s, f a =ᶠ[nhds x] g a) :
    (fun y => ∑ a ∈ s, f a y) =ᶠ[nhds x] (fun y => ∑ a ∈ s, g a y) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact EventuallyEq.of_eq (by funext y; simp)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private theorem attach_sum_eq_dite {α M : Type} [AddCommMonoid M] (s : Finset α)
    (f : (a : α) → a ∈ s → M) :
    (∑ x ∈ s.attach, f x.1 x.2) = ∑ a ∈ s, if h : a ∈ s then f a h else 0 := by
  classical
  have hcongr : (∑ x ∈ s.attach, f x.1 x.2) =
      ∑ x ∈ s.attach, (if h : x.1 ∈ s then f x.1 h else 0) := by
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [dif_pos x.2]
  rw [hcongr]
  exact Finset.sum_attach s (fun a => if h : a ∈ s then f a h else 0)

private theorem isOpen_finset_biInter {d : ℕ} (s : Finset ℝ) (U : ℝ → Set (ComplexSpace d))
    (hU : ∀ a ∈ s, IsOpen (U a)) : IsOpen (⋂ a ∈ (s : Set ℝ), U a) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hEq : (⋂ a ∈ ((∅ : Finset ℝ) : Set ℝ), U a) = Set.univ := by
      ext x
      simp
    simpa [hEq] using (isOpen_univ : IsOpen (Set.univ : Set (ComplexSpace d)))
  | insert a s ha ih =>
    have hEq : (⋂ b ∈ ((insert a s : Finset ℝ) : Set ℝ), U b) =
        U a ∩ ⋂ b ∈ (s : Set ℝ), U b := by
      ext x
      simp only [Finset.mem_coe, Finset.mem_insert, Set.mem_iInter, Set.mem_inter_iff]
      constructor
      · intro hx
        exact ⟨hx a (Or.inl rfl), fun b hb => hx b (Or.inr hb)⟩
      · intro hx b hb
        rcases hb with rfl | hb
        · exact hx.1
        · exact hx.2 b hb
    rw [hEq]
    exact (hU a (Finset.mem_insert_self a s)).inter
      (ih fun b hb => hU b (Finset.mem_insert_of_mem hb))

private theorem bandWeight_contDiffOn {sign : Bool} {lift : Tag} {x : ComplexSpace (n + k)}
    (ρ : RepresentativeAt (C.logarithm sign i i) lift x) (a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (bandWeight ρ a)
      ((C.logarithm sign i i).domain ρ.representative) := by
  unfold bandWeight
  exact (((contDiffOn_const (c := -(a : ℂ))).mul
      (((C.logarithm sign i i).smooth ρ.representative).cexp)).cexp)

private theorem bandWeight_mul {sign : Bool} {lift : Tag} {x : ComplexSpace (n + k)}
    (ρ : RepresentativeAt (C.logarithm sign i i) lift x) (a b : ℝ) (y : ComplexSpace (n + k)) :
    bandWeight ρ a y * bandWeight ρ b y = bandWeight ρ (a + b) y := by
  unfold bandWeight
  rw [← Complex.exp_add]
  congr 1
  rw [Complex.ofReal_add, ← add_mul]
  congr 1
  rw [← neg_add]

private theorem bandWeight_eventuallyEq {sign : Bool} {lift : Tag} {x : ComplexSpace (n + k)}
    (ρ σ : RepresentativeAt (C.logarithm sign i i) lift x) (a : ℝ) :
    bandWeight ρ a =ᶠ[nhds x] bandWeight σ a := by
  have hlog := representative_value_eventuallyEq (C.logarithm sign i i) ρ σ
  unfold bandWeight
  exact hlog.fun_comp (fun t : ℂ => Complex.exp (-(a : ℂ) * Complex.exp t))

private theorem terms_eq_empty_of_nonpos (s : TailSeries C D i hi) {c₀ : ℝ} (hc₀ : c₀ ≤ 0) :
    s.terms c₀ = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr ?_
  intro a ha
  obtain ⟨hs, hlt⟩ := (TailSeries.mem_terms s c₀ a).mp ha
  linarith [s.nonneg a hs]

private theorem terms_sum_zero_of_nonpos (s : TailSeries C D i hi) {c₀ : ℝ} (hc₀ : c₀ ≤ 0)
    {M : Type} [AddCommMonoid M] (f : {x // x ∈ s.terms c₀} → M) :
    ∑ x ∈ (s.terms c₀).attach, f x = 0 := by
  refine Finset.sum_eq_zero ?_
  intro x _
  exfalso
  have hmem := (TailSeries.mem_terms s c₀ x.1).mp x.2
  linarith [s.nonneg x.1 hmem.1]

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

private theorem exists_fold_value (s₁ s₂ : TailSeries C D i hi) (sign : Bool)
    (ps : List (ℝ × ℝ)) (v1 v2 : ℝ → ComplexSpace (n + k) → ℂ) {t : Tag}
    {x : ComplexSpace (n + k)}
    (hv1 : ∀ q ∈ ps, ∃ r : RepresentativeAt ((s₁.coef q.1).fn sign) t x,
      ((s₁.coef q.1).fn sign).value r.representative = v1 q.1)
    (hv2 : ∀ q ∈ ps, ∃ r : RepresentativeAt ((s₂.coef q.2).fn sign) t x,
      ((s₂.coef q.2).fn sign).value r.representative = v2 q.2) :
    ∃ r : RepresentativeAt (pairFold s₁ s₂ sign ps) t x,
      (pairFold s₁ s₂ sign ps).value r.representative =
        fun y => (ps.map fun q => v1 q.1 y * v2 q.2 y).sum := by
  induction ps with
  | nil =>
    obtain ⟨r0⟩ := rep_liftedConstant (0 : ℂ) t x
    obtain ⟨s, hs⟩ := rep_of_fn_eq (pairFold_nil s₁ s₂ sign).symm r0
    refine ⟨s, ?_⟩
    funext y
    rw [congrFun hs y]
    simp [liftedConstant, List.map_nil, List.sum_nil]
  | cons q ps ih =>
    obtain ⟨r1, hr1⟩ := hv1 q (List.mem_cons_self)
    obtain ⟨r2, hr2⟩ := hv2 q (List.mem_cons_self)
    let rm0 := mulRepAt r1 r2
    have hrm0 : (liftedMul ((s₁.coef q.1).fn sign) ((s₂.coef q.2).fn sign)).value
        rm0.representative = fun y => v1 q.1 y * v2 q.2 y := by
      funext y
      rw [mulRepAt_value, congrFun hr1 y, congrFun hr2 y]
    have hm : ∃ rm : RepresentativeAt (pairLift s₁ s₂ sign q) t x,
        (pairLift s₁ s₂ sign q).value rm.representative = fun y => v1 q.1 y * v2 q.2 y := by
      simpa [pairLift] using ⟨rm0, hrm0⟩
    obtain ⟨rm, hrm⟩ := hm
    obtain ⟨rt, hrt⟩ := ih (fun p hp => hv1 p (List.mem_cons_of_mem q hp))
      (fun p hp => hv2 p (List.mem_cons_of_mem q hp))
    let ra := addRepAt rm rt
    have hra : (liftedAdd (pairLift s₁ s₂ sign q) (pairFold s₁ s₂ sign ps)).value
        ra.representative =
        fun y => v1 q.1 y * v2 q.2 y + (ps.map fun p => v1 p.1 y * v2 p.2 y).sum := by
      funext y
      rw [addRepAt_value, congrFun hrm y, congrFun hrt y]
    obtain ⟨s, hs⟩ := rep_of_fn_eq (pairFold_cons s₁ s₂ sign q ps).symm ra
    refine ⟨s, ?_⟩
    funext y
    rw [congrFun hs y, congrFun hra y]
    simp [List.map_cons, List.sum_cons]

private theorem pairsFinset_eq_fiber (s₁ s₂ : TailSeries C D i hi) {c₀ a : ℝ} (ha : a < c₀) :
    (TailSeries.pairs_finite s₁ s₂ a).toFinset =
      ((s₁.terms c₀) ×ˢ (s₂.terms c₀)).filter (fun q => q.1 + q.2 = a) := by
  classical
  ext q
  constructor
  · intro hq
    have hset : q ∈ TailSeries.pairs s₁ s₂ a :=
      (Set.Finite.mem_toFinset (TailSeries.pairs_finite s₁ s₂ a)).mp hq
    simp only [TailSeries.pairs, Set.mem_setOf_eq] at hset
    have hlt := pair_exponents_lt ha hset
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hset.2.2⟩
    · exact (TailSeries.mem_terms s₁ c₀ q.1).mpr ⟨hset.1, hlt.1⟩
    · exact (TailSeries.mem_terms s₂ c₀ q.2).mpr ⟨hset.2.1, hlt.2⟩
  · intro hq
    obtain ⟨hp, hsum⟩ := Finset.mem_filter.mp hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    obtain ⟨hs1, _⟩ := (TailSeries.mem_terms s₁ c₀ q.1).mp h1
    obtain ⟨hs2, _⟩ := (TailSeries.mem_terms s₂ c₀ q.2).mp h2
    exact (Set.Finite.mem_toFinset (TailSeries.pairs_finite s₁ s₂ a)).mpr
      (by simpa [TailSeries.pairs] using ⟨hs1, hs2, hsum⟩)

set_option maxHeartbeats 2000000 in
private theorem productCoef_eventually_fiber (s₁ s₂ : TailSeries C D i hi)
    (control : s₁.ProductControl s₂) {c₀ a : ℝ}
    (hlt : a < c₀) (sign : Bool) {t : Tag} {x : ComplexSpace (n + k)}
    (v1 v2 : ℝ → ComplexSpace (n + k) → ℂ)
    (hv1 : ∀ q ∈ (TailSeries.pairs_finite s₁ s₂ a).toFinset.toList,
      ∃ r : RepresentativeAt ((s₁.coef q.1).fn sign) t x,
        ((s₁.coef q.1).fn sign).value r.representative = v1 q.1)
    (hv2 : ∀ q ∈ (TailSeries.pairs_finite s₁ s₂ a).toFinset.toList,
      ∃ r : RepresentativeAt ((s₂.coef q.2).fn sign) t x,
        ((s₂.coef q.2).fn sign).value r.representative = v2 q.2)
    (r : RepresentativeAt (((s₁.mul s₂ control).coef a).fn sign) t x) :
    (((s₁.mul s₂ control).coef a).fn sign).value r.representative =ᶠ[nhds x]
      fun y => ∑ q ∈ ((s₁.terms c₀) ×ˢ (s₂.terms c₀)).filter (fun q => q.1 + q.2 = a),
        v1 q.1 y * v2 q.2 y := by
  let ps := (TailSeries.pairs_finite s₁ s₂ a).toFinset.toList
  obtain ⟨sFold, hsFold⟩ := rep_of_fn_eq (mul_coef_fn s₁ s₂ control a sign) r
  obtain ⟨sCan, hsCan⟩ := exists_fold_value s₁ s₂ sign ps v1 v2 hv1 hv2
  have hev := representative_value_eventuallyEq (pairFold s₁ s₂ sign ps) sFold sCan
  have hlist : (pairFold s₁ s₂ sign ps).value sCan.representative =
      fun y => ∑ q ∈ ((s₁.terms c₀) ×ˢ (s₂.terms c₀)).filter (fun q => q.1 + q.2 = a),
        v1 q.1 y * v2 q.2 y := by
    refine hsCan.trans ?_
    funext y
    have hmap := Finset.sum_map_toList (TailSeries.pairs_finite s₁ s₂ a).toFinset
      (fun q => v1 q.1 y * v2 q.2 y)
    rw [hmap]
    rw [pairsFinset_eq_fiber s₁ s₂ hlt]
  exact (EventuallyEq.of_eq hsFold.symm).trans (hev.trans (EventuallyEq.of_eq hlist))

private def approxConst {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) (c₀ : ℝ) (hc₀ : c₀ ≤ cmax) : ℝ :=
  (h.approx c₀ hc₀).choose

private def approxThreshold {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) (c₀ : ℝ) (hc₀ : c₀ ≤ cmax) : RateThreshold m :=
  (h.approx c₀ hc₀).choose_spec.choose

private theorem approxThreshold_family {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) (c₀ : ℝ) (hc₀ : c₀ ≤ cmax) :
    FamilyThreshold A (approxThreshold h c₀ hc₀) :=
  (h.approx c₀ hc₀).choose_spec.choose_spec.1

private theorem approx_jet {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) {c₀ : ℝ} (hc₀ : c₀ ≤ cmax) {mem : ι} {sign : Bool}
    {z : ℂ} (hz : z ∈ bandFringe A E mem sign i)
    (hr : (approxThreshold h c₀ hc₀).Ready (A.test mem).path z.re)
    (ρ : RepresentativeAt (C.logarithm sign i i) ((E mem).lift sign i) ((A.test mem).input z))
    (r : ∀ c' ∈ s.terms c₀, RepresentativeAt ((s.coef c').fn sign)
      ((E mem).lift sign ⟨i.val + 1, hi⟩) ((A.test mem).input z)) :
    JetBound (fun y => g mem sign z y - ∑ c' ∈ (s.terms c₀).attach,
        bandWeight ρ c'.1 y * ((s.coef c'.1).fn sign).value (r c'.1 c'.2).representative y)
      ((A.test mem).input z) N
      (approxConst h c₀ hc₀ * Real.exp (-(c₀ - η) *
        (((A.test mem).geometry.determination sign i).scale i z).re)) :=
  (h.approx c₀ hc₀).choose_spec.choose_spec.2 mem sign z hz hr ρ r

private theorem approx_zero_jet {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) (hc : 0 ≤ cmax) {mem : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E mem sign i)
    (hr : (approxThreshold h 0 hc).Ready (A.test mem).path z.re)
    (ρ : RepresentativeAt (C.logarithm sign i i) ((E mem).lift sign i) ((A.test mem).input z)) :
    JetBound (g mem sign z) ((A.test mem).input z) N
      (approxConst h 0 hc * Real.exp (η *
        (((A.test mem).geometry.determination sign i).scale i z).re)) := by
  have hT : s.terms 0 = ∅ := terms_eq_empty_of_nonpos s (le_refl 0)
  let r0 : ∀ c' ∈ s.terms 0, RepresentativeAt ((s.coef c').fn sign)
      ((E mem).lift sign ⟨i.val + 1, hi⟩) ((A.test mem).input z) :=
    fun c' hc' => by
      have hc'' : c' ∈ (∅ : Finset ℝ) := by simpa [hT] using hc'
      exact (Finset.notMem_empty c' hc'').elim
  have hb := approx_jet h (c₀ := 0) hc hz hr ρ r0
  have hfun : (fun y => g mem sign z y - ∑ c' ∈ (s.terms 0).attach,
      bandWeight ρ c'.1 y * ((s.coef c'.1).fn sign).value (r0 c'.1 c'.2).representative y) =
      g mem sign z := by
    funext y
    rw [terms_sum_zero_of_nonpos s (le_refl 0)]
    simp
  have hexp : approxConst h 0 hc * Real.exp (-(0 - η) *
      (((A.test mem).geometry.determination sign i).scale i z).re) =
      approxConst h 0 hc * Real.exp (η *
        (((A.test mem).geometry.determination sign i).scale i z).re) := by
    congr 1
    apply congrArg Real.exp
    ring
  exact (JetBound.of_eq hfun hb).mono (le_of_eq hexp)

private def weightScale (F : FlagSignature m k) (i : Fin m) (B0 : ℝ) (len : ℕ) (c : ℝ) : ℝ :=
  (len.factorial : ℝ) *
    (max 1 ((2 : ℝ) ^ len * |c| *
      (scaleJetConst F len * B0 * (((m : ℝ) + 1) * Real.exp 1)) ^
        ((2 * (len + 1)) ^ (m - i.val)))) ^ len

private theorem weightScale_eq (B0 c : ℝ) (word : List (ComplexDerivativeSlot (n + k))) :
    Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F i word c B0
        (((m : ℝ) + 1) * Real.exp 1) =
      weightScale F i B0 word.length c := by
  unfold Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor weightScale
  rfl

private theorem weightScale_nonneg (B0 : ℝ) (len : ℕ) (c : ℝ) :
    0 ≤ weightScale F i B0 len c := by
  unfold weightScale
  have hfact : (0 : ℝ) ≤ len.factorial := by exact_mod_cast Nat.zero_le len.factorial
  have hmax : (0 : ℝ) ≤ max 1 ((2 : ℝ) ^ len * |c| *
      (scaleJetConst F len * B0 * (((m : ℝ) + 1) * Real.exp 1)) ^
        ((2 * (len + 1)) ^ (m - i.val))) :=
    le_trans zero_le_one (le_max_left _ _)
  exact mul_nonneg hfact (pow_nonneg hmax _)

private def weightPref (F : FlagSignature m k) (i : Fin m) (B0 : ℝ) (N : ℕ) (c : ℝ) : ℝ :=
  ∑ len ∈ Finset.range (N + 1), weightScale F i B0 len c

private theorem weightPref_nonneg (B0 : ℝ) (N : ℕ) (c : ℝ) :
    0 ≤ weightPref F i B0 N c := by
  unfold weightPref
  exact Finset.sum_nonneg fun len _ => weightScale_nonneg B0 len c

private theorem weightScale_le_pref {B0 : ℝ} {N len : ℕ} {c : ℝ} (hlen : len ≤ N) :
    weightScale F i B0 len c ≤ weightPref F i B0 N c := by
  unfold weightPref
  exact Finset.single_le_sum (fun j _ => weightScale_nonneg B0 j c)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hlen))

private def lossConstant (B : DifferentiatedPacketBounds A E) (δ : ℝ) (hδ : 0 < δ) : ℝ :=
  (Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJet_family_small_loss B δ hδ).choose

private theorem lossConstant_one (B : DifferentiatedPacketBounds A E) (δ : ℝ) (hδ : 0 < δ) :
    1 ≤ lossConstant B δ hδ :=
  (Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJet_family_small_loss B δ hδ).choose_spec.1

private theorem bandWeight_jetBound (B : DifferentiatedPacketBounds A E) (N : ℕ) {δ : ℝ}
    (hδ : 0 < δ)
    (hNW : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ W.derivatives)
    {mem : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E mem sign i)
    (hrB : B.threshold.Ready (A.test mem).path z.re)
    (hrL : (Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold A δ).Ready
      (A.test mem).path z.re)
    (ρ : RepresentativeAt (C.logarithm sign i i) ((E mem).lift sign i) ((A.test mem).input z))
    (a : ℝ) :
    JetBound (bandWeight ρ a) ((A.test mem).input z) N
      (weightPref F i (lossConstant B δ hδ) N a *
        Real.exp (-(a - δ) *
          (((A.test mem).geometry.determination sign i).scale i z).re)) := by
  let x := (A.test mem).input z
  obtain ⟨room, hx, htag, _, _⟩ := exists_band_room (E mem) sign i hz.1.1
  let ρR : RepresentativeAt (C.logarithm sign i i) ((E mem).lift sign i) x :=
    ⟨room.logarithm i, ((room.mem_domain x).mp hx).1 i, (room.logarithm_lift i).trans htag⟩
  have hroomFun : bandWeight ρR a = fun y => Complex.exp (-(a : ℂ) * room.scaleValue i y) := by
    funext y
    unfold bandWeight CurrentRoom.scaleValue
    rfl
  let Y := (((A.test mem).geometry.determination sign i).scale i z).re
  have hroomJB : JetBound (fun y => Complex.exp (-(a : ℂ) * room.scaleValue i y)) x N
      (weightPref F i (lossConstant B δ hδ) N a * Real.exp (-(a - δ) * Y)) := by
    intro w hw
    rw [transitionWeightJet_eq_complexIndependentJet (E mem) sign i a w hz.1.1 room hx htag]
    let small :=
      Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJet_family_small_loss B δ hδ
    have hloss := small.choose_spec.2 mem sign i a w (hNW w hw) z
      (BandRoom.fringe_subset_belowSide _ hz.1) hrB hrL
    refine hloss.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    rw [weightScale_eq small.choose a w]
    exact weightScale_le_pref hw
  exact JetBound.of_eventuallyEq (bandWeight_eventuallyEq ρ ρR a).symm
    (JetBound.of_eq hroomFun.symm hroomJB)

private theorem exp_gap_le_target {c₀ η₁ η₂ δ Y : ℝ} (hδ : 0 ≤ δ) (hY : 0 ≤ Y) :
    Real.exp (-(c₀ - η₁ - η₂) * Y) ≤ Real.exp (-(c₀ - η₁ - η₂ - δ) * Y) := by
  apply Real.exp_le_exp.mpr
  have hcoef : -(c₀ - η₁ - η₂) ≤ -(c₀ - η₁ - η₂ - δ) := by linarith
  exact mul_le_mul_of_nonneg_right hcoef hY

private theorem exp_nonpos_le_target {c₀ η₁ η₂ δ Y : ℝ} (hc₀ : c₀ ≤ δ) (hY : 0 ≤ Y) :
    Real.exp ((η₁ + η₂) * Y) ≤ Real.exp (-(c₀ - η₁ - η₂ - δ) * Y) := by
  apply Real.exp_le_exp.mpr
  have hcoef : η₁ + η₂ ≤ -(c₀ - η₁ - η₂ - δ) := by linarith
  exact mul_le_mul_of_nonneg_right hcoef hY

private theorem exp_double_le_target {c₀ η₁ η₂ δ Y : ℝ} (hc₀ : -δ ≤ c₀) (hY : 0 ≤ Y) :
    Real.exp (-(2 * c₀ - η₁ - η₂) * Y) ≤ Real.exp (-(c₀ - η₁ - η₂ - δ) * Y) := by
  apply Real.exp_le_exp.mpr
  have hcoef : -(2 * c₀ - η₁ - η₂) ≤ -(c₀ - η₁ - η₂ - δ) := by linarith
  exact mul_le_mul_of_nonneg_right hcoef hY

private theorem exp_high_le_target {a c₀ η₁ η₂ δ Y : ℝ} (ha : c₀ ≤ a) (hY : 0 ≤ Y) :
    Real.exp (-(a - δ - η₁ - η₂) * Y) ≤ Real.exp (-(c₀ - η₁ - η₂ - δ) * Y) := by
  apply Real.exp_le_exp.mpr
  have hcoef : -(a - δ - η₁ - η₂) ≤ -(c₀ - η₁ - η₂ - δ) := by linarith
  exact mul_le_mul_of_nonneg_right hcoef hY

private theorem exp_mul_combine (p a b u v : ℝ) :
    p * (a * Real.exp u) * (b * Real.exp v) = (p * a * b) * Real.exp (u + v) := by
  calc
    p * (a * Real.exp u) * (b * Real.exp v) = (p * a * b) * (Real.exp u * Real.exp v) := by ring
    _ = (p * a * b) * Real.exp (u + v) := by rw [← Real.exp_add]

private theorem exp_shift_target {c₀ η₁ η₂ δ Y : ℝ} :
    Real.exp (-(c₀ - η₁ - η₂ - δ) * Y) = Real.exp (-(c₀ - (η₁ + η₂ + δ)) * Y) := by
  congr 1
  ring

private theorem weight_exp_combine (p g1 g2 a δ η₁ η₂ Y : ℝ) (N : ℕ) :
    (2 : ℝ) ^ N * ((2 : ℝ) ^ N * (p * Real.exp (-(a - δ) * Y)) * (g1 * Real.exp (η₁ * Y))) *
        (g2 * Real.exp (η₂ * Y)) =
      ((2 : ℝ) ^ N * (2 : ℝ) ^ N * p * g1 * g2) * Real.exp (-(a - δ - η₁ - η₂) * Y) := by
  have hexp : Real.exp (-(a - δ) * Y) * Real.exp (η₁ * Y) * Real.exp (η₂ * Y) =
      Real.exp (-(a - δ - η₁ - η₂) * Y) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    (2 : ℝ) ^ N * ((2 : ℝ) ^ N * (p * Real.exp (-(a - δ) * Y)) * (g1 * Real.exp (η₁ * Y))) *
          (g2 * Real.exp (η₂ * Y))
        = ((2 : ℝ) ^ N * (2 : ℝ) ^ N * p * g1 * g2) *
          (Real.exp (-(a - δ) * Y) * Real.exp (η₁ * Y) * Real.exp (η₂ * Y)) := by ring
    _ = ((2 : ℝ) ^ N * (2 : ℝ) ^ N * p * g1 * g2) * Real.exp (-(a - δ - η₁ - η₂) * Y) := by
          rw [hexp]

private theorem const_nonneg_of_jet {d : ℕ} {f : ComplexSpace d → ℂ} {x : ComplexSpace d}
    {N : ℕ} {K E : ℝ} (hE : 0 < E) (hb : JetBound f x N (K * E)) : 0 ≤ K :=
  (mul_nonneg_iff_of_pos_right hE).mp hb.nonneg

private theorem square_split {c₀ : ℝ} (T1 T2 : Finset ℝ) (W : ℝ → ComplexSpace (n + k) → ℂ)
    (v1 v2 : ℝ → ComplexSpace (n + k) → ℂ)
    (hW : ∀ a b y, W a y * W b y = W (a + b) y) (y : ComplexSpace (n + k)) :
    (∑ a ∈ T1, W a y * v1 a y) * (∑ b ∈ T2, W b y * v2 b y) =
      (∑ q ∈ (T1 ×ˢ T2).filter (fun q => q.1 + q.2 < c₀),
          W (q.1 + q.2) y * v1 q.1 y * v2 q.2 y) +
        ∑ q ∈ (T1 ×ˢ T2).filter (fun q => c₀ ≤ q.1 + q.2),
          W (q.1 + q.2) y * v1 q.1 y * v2 q.2 y := by
  classical
  have hmul := Finset.sum_mul_sum T1 T2 (fun a => W a y * v1 a y) (fun b => W b y * v2 b y)
  have hterm : ∑ a ∈ T1, ∑ b ∈ T2, (W a y * v1 a y) * (W b y * v2 b y) =
      ∑ a ∈ T1, ∑ b ∈ T2, W (a + b) y * v1 a y * v2 b y := by
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro b _
    calc
      (W a y * v1 a y) * (W b y * v2 b y) = (W a y * W b y) * (v1 a y * v2 b y) := by ring
      _ = W (a + b) y * (v1 a y * v2 b y) := by rw [hW a b y]
      _ = W (a + b) y * v1 a y * v2 b y := by ring
  rw [hmul, hterm, ← Finset.sum_product']
  have hnot : (T1 ×ˢ T2).filter (fun q => ¬ (q.1 + q.2 < c₀)) =
      (T1 ×ˢ T2).filter (fun q => c₀ ≤ q.1 + q.2) := by
    ext q
    simp [not_lt]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (T1 ×ˢ T2) (fun q => q.1 + q.2 < c₀)
    (fun q => W (q.1 + q.2) y * v1 q.1 y * v2 q.2 y)).symm
  rw [hsplit, hnot]

private theorem fiber_sum_eq_low {c₀ : ℝ} (T1 T2 Tp : Finset ℝ)
    (hTp : ∀ q ∈ T1 ×ˢ T2, q.1 + q.2 ∈ Tp ↔ q.1 + q.2 < c₀) (W : ℝ → ℂ) (v : ℝ × ℝ → ℂ) :
    (∑ a ∈ Tp, W a * ∑ q ∈ (T1 ×ˢ T2).filter (fun q => q.1 + q.2 = a), v q) =
      ∑ q ∈ (T1 ×ˢ T2).filter (fun q => q.1 + q.2 < c₀), W (q.1 + q.2) * v q := by
  classical
  have hpull : (∑ a ∈ Tp, W a * ∑ q ∈ (T1 ×ˢ T2).filter (fun q => q.1 + q.2 = a), v q) =
      ∑ a ∈ Tp, ∑ q ∈ (T1 ×ˢ T2).filter (fun q => q.1 + q.2 = a), W a * v q := by
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [Finset.mul_sum]
  have hrew : (∑ a ∈ Tp, ∑ q ∈ (T1 ×ˢ T2).filter (fun q => q.1 + q.2 = a), W a * v q) =
      ∑ a ∈ Tp, ∑ q ∈ (T1 ×ˢ T2).filter (fun q => q.1 + q.2 = a), W (q.1 + q.2) * v q := by
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro q hq
    rw [(Finset.mem_filter.mp hq).2]
  rw [hpull, hrew]
  rw [Finset.sum_fiberwise_eq_sum_filter (T1 ×ˢ T2) Tp (fun q => q.1 + q.2)
    (fun q => W (q.1 + q.2) * v q)]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext q
  simp only [Finset.mem_filter]
  constructor
  · intro hq
    exact ⟨hq.1, (hTp q hq.1).mp hq.2⟩
  · intro hq
    exact ⟨hq.1, (hTp q hq.1).mpr hq.2⟩

set_option maxHeartbeats 8000000 in
private theorem mul_approx
    {g₁ g₂ : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s₁ s₂ : TailSeries C D i hi} {N : ℕ} {η₁ η₂ δ c : ℝ}
    (control : s₁.ProductControl s₂)
    (h₁ : BandApprox A E g₁ s₁ N η₁ c) (h₂ : BandApprox A E g₂ s₂ N η₂ c)
    (B : DifferentiatedPacketBounds A E)
    (hNW : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ W.derivatives)
    (hδ : 0 < δ) (hc : 0 ≤ c) :
    ∀ c₀ ≤ c, ∃ (K : ℝ) (H : RateThreshold m),
      FamilyThreshold A H ∧ ∀ mem sign z,
        z ∈ bandFringe A E mem sign i →
        H.Ready (A.test mem).path z.re →
        ∀ (ρ : RepresentativeAt (C.logarithm sign i i) ((E mem).lift sign i)
            ((A.test mem).input z))
          (r : ∀ c' ∈ (s₁.mul s₂ control).terms c₀,
            RepresentativeAt (((s₁.mul s₂ control).coef c').fn sign)
              ((E mem).lift sign ⟨i.val + 1, hi⟩) ((A.test mem).input z)),
          JetBound (fun y => g₁ mem sign z y * g₂ mem sign z y -
              ∑ c' ∈ ((s₁.mul s₂ control).terms c₀).attach, bandWeight ρ c'.1 y *
                (((s₁.mul s₂ control).coef c'.1).fn sign).value (r c'.1 c'.2).representative y)
            ((A.test mem).input z) N
            (K * Real.exp (-(c₀ - (η₁ + η₂ + δ)) *
              (((A.test mem).geometry.determination sign i).scale i z).re)) := by
  intro c₀ hc₀
  by_cases hnp : c₀ ≤ 0
  · let K1 := approxConst h₁ 0 hc
    let K2 := approxConst h₂ 0 hc
    let H1 := approxThreshold h₁ 0 hc
    let H2 := approxThreshold h₂ 0 hc
    let K := (2 : ℝ) ^ N * K1 * K2
    refine ⟨K, concatThreshold [H1, H2], ?_, ?_⟩
    · refine concatThreshold_family _ ?_
      intro t ht
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl
      · exact approxThreshold_family h₁ 0 hc
      · exact approxThreshold_family h₂ 0 hc
    · intro mem sign z hz hr ρ r
      let x := (A.test mem).input z
      let Y := (((A.test mem).geometry.determination sign i).scale i z).re
      have hr1 := concatThreshold_ready [H1, H2] hr (List.mem_cons_self)
      have hr2 := concatThreshold_ready [H1, H2] hr
        (List.mem_cons_of_mem H1 (List.mem_cons_self))
      obtain ⟨U1, hU1, hx1, hg1⟩ := h₁.smooth mem sign z hz
      obtain ⟨U2, hU2, hx2, hg2⟩ := h₂.smooth mem sign z hz
      let U := U1 ∩ U2
      have hb1 := approx_zero_jet h₁ hc hz hr1 ρ
      have hb2 := approx_zero_jet h₂ hc hz hr2 ρ
      have hmul := jetBound_mul (hU1.inter hU2) (hg1.mono Set.inter_subset_left)
        (hg2.mono Set.inter_subset_right) ⟨hx1, hx2⟩ hb1 hb2
      have hY := (fringe_scale_re_pos hz).le
      have hK1 := const_nonneg_of_jet (Real.exp_pos _) hb1
      have hK2 := const_nonneg_of_jet (Real.exp_pos _) hb2
      have hKnn : 0 ≤ K := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) N) hK1) hK2
      have hexp : Real.exp ((η₁ + η₂) * Y) ≤
          Real.exp (-(c₀ - (η₁ + η₂ + δ)) * Y) :=
        (exp_nonpos_le_target (le_trans hnp hδ.le) hY).trans (le_of_eq exp_shift_target)
      have hle : (2 : ℝ) ^ N * (K1 * Real.exp (η₁ * Y)) * (K2 * Real.exp (η₂ * Y)) ≤
          K * Real.exp (-(c₀ - (η₁ + η₂ + δ)) * Y) := by
        rw [mul_growth_combine K1 K2 η₁ η₂ Y N]
        simpa [K] using mul_le_mul_of_nonneg_left hexp hKnn
      have hfun : (fun y => g₁ mem sign z y * g₂ mem sign z y) =
          fun y => g₁ mem sign z y * g₂ mem sign z y -
            ∑ c' ∈ ((s₁.mul s₂ control).terms c₀).attach, bandWeight ρ c'.1 y *
              (((s₁.mul s₂ control).coef c'.1).fn sign).value (r c'.1 c'.2).representative y := by
        funext y
        rw [terms_sum_zero_of_nonpos (s₁.mul s₂ control) hnp]
        simp
      exact JetBound.of_eq hfun (hmul.mono hle)
  · have hpos : 0 < c₀ := not_le.mp hnp
    let K1r := approxConst h₁ c₀ hc₀
    let K1f := approxConst h₁ 0 hc
    let K2r := approxConst h₂ c₀ hc₀
    let K2f := approxConst h₂ 0 hc
    let B0 := lossConstant B δ hδ
    let t1c := approxThreshold h₁ c₀ hc₀
    let t1f := approxThreshold h₁ 0 hc
    let t2c := approxThreshold h₂ c₀ hc₀
    let t2f := approxThreshold h₂ 0 hc
    let tB := B.threshold
    let tL := Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold A δ
    let T1 := s₁.terms c₀
    let T2 := s₂.terms c₀
    let Tp := (s₁.mul s₂ control).terms c₀
    let pairsAll := T1 ×ˢ T2
    let lowPairs := pairsAll.filter (fun q => q.1 + q.2 < c₀)
    let highPairs := pairsAll.filter (fun q => c₀ ≤ q.1 + q.2)
    let Cq (q : ℝ × ℝ) : ℝ := (2 : ℝ) ^ N * (2 : ℝ) ^ N * weightPref F i B0 N (q.1 + q.2) *
      exponentGrowth h₁ q.1 * exponentGrowth h₂ q.2
    let Phigh := ∑ q ∈ highPairs, Cq q
    let P1 := (2 : ℝ) ^ N * K1r * K2f
    let P2a := (2 : ℝ) ^ N * K1f * K2r
    let P2b := (2 : ℝ) ^ N * K1r * K2r
    let KK := P1 + P2a + P2b + Phigh
    let Hs0 : List (RateThreshold m) := [t1c, t1f, t2c, t2f, tB, tL]
    let Hs1 := T1.toList.map (exponentThreshold h₁)
    let Hs2 := T2.toList.map (exponentThreshold h₂)
    let H := concatThreshold ((Hs0 ++ Hs1) ++ Hs2)
    refine ⟨KK, H, ?_, ?_⟩
    · refine concatThreshold_family ((Hs0 ++ Hs1) ++ Hs2) ?_
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · rcases List.mem_append.mp ht with ht | ht
        · simp only [Hs0, List.mem_cons, List.mem_nil_iff, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
          · exact approxThreshold_family h₁ c₀ hc₀
          · exact approxThreshold_family h₁ 0 hc
          · exact approxThreshold_family h₂ c₀ hc₀
          · exact approxThreshold_family h₂ 0 hc
          · exact B.threshold_expressions
          · exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold_expressions A δ
        · obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
          exact exponentThreshold_family h₁ a
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
        exact exponentThreshold_family h₂ a
    · intro mem sign z hz hr ρ r
      let x := (A.test mem).input z
      let Y := (((A.test mem).geometry.determination sign i).scale i z).re
      let targetE := Real.exp (-(c₀ - (η₁ + η₂ + δ)) * Y)
      let liftC := (E mem).lift sign ⟨i.val + 1, hi⟩
      have hr0 : ∀ t ∈ Hs0, t.Ready (A.test mem).path z.re :=
        fun t ht => concatThreshold_ready _ hr
          (List.mem_append_left Hs2 (List.mem_append_left Hs1 ht))
      have hr1c := hr0 t1c List.mem_cons_self
      have hr1f := hr0 t1f (List.mem_cons_of_mem _ List.mem_cons_self)
      have hr2c := hr0 t2c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hr2f := hr0 t2f (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hrB := hr0 tB (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      have hrL := hr0 tL (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))
      have hrE1 : ∀ a ∈ T1, (exponentThreshold h₁ a).Ready (A.test mem).path z.re := by
        intro a ha
        exact concatThreshold_ready _ hr (List.mem_append_left Hs2
          (List.mem_append_right Hs0 (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩)))
      have hrE2 : ∀ a ∈ T2, (exponentThreshold h₂ a).Ready (A.test mem).path z.re := by
        intro a ha
        exact concatThreshold_ready _ hr (List.mem_append_right (Hs0 ++ Hs1)
          (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩))
      let r1 : ∀ a ∈ T1, RepresentativeAt ((s₁.coef a).fn sign) liftC x :=
        fun a ha => Classical.choice (h₁.reps a ((TailSeries.mem_terms s₁ c₀ a).mp ha).1
          (lt_of_lt_of_le ((TailSeries.mem_terms s₁ c₀ a).mp ha).2 hc₀) mem sign z hz)
      let r2 : ∀ a ∈ T2, RepresentativeAt ((s₂.coef a).fn sign) liftC x :=
        fun a ha => Classical.choice (h₂.reps a ((TailSeries.mem_terms s₂ c₀ a).mp ha).1
          (lt_of_lt_of_le ((TailSeries.mem_terms s₂ c₀ a).mp ha).2 hc₀) mem sign z hz)
      let v1 : ℝ → ComplexSpace (n + k) → ℂ := fun a =>
        if h : a ∈ T1 then ((s₁.coef a).fn sign).value (r1 a h).representative else fun _ => 0
      let v2 : ℝ → ComplexSpace (n + k) → ℂ := fun a =>
        if h : a ∈ T2 then ((s₂.coef a).fn sign).value (r2 a h).representative else fun _ => 0
      let S1 : ComplexSpace (n + k) → ℂ := fun y => ∑ c' ∈ T1.attach,
        bandWeight ρ c'.1 y * ((s₁.coef c'.1).fn sign).value (r1 c'.1 c'.2).representative y
      let S2 : ComplexSpace (n + k) → ℂ := fun y => ∑ c' ∈ T2.attach,
        bandWeight ρ c'.1 y * ((s₂.coef c'.1).fn sign).value (r2 c'.1 c'.2).representative y
      let Sprod : ComplexSpace (n + k) → ℂ := fun y => ∑ c' ∈ Tp.attach,
        bandWeight ρ c'.1 y *
          (((s₁.mul s₂ control).coef c'.1).fn sign).value (r c'.1 c'.2).representative y
      let term (q : ℝ × ℝ) : ComplexSpace (n + k) → ℂ :=
        fun y => bandWeight ρ (q.1 + q.2) y * v1 q.1 y * v2 q.2 y
      let low : ComplexSpace (n + k) → ℂ := fun y => ∑ q ∈ lowPairs, term q y
      let high : ComplexSpace (n + k) → ℂ := fun y => ∑ q ∈ highPairs, term q y
      have hS1plain : S1 = fun y => ∑ a ∈ T1, bandWeight ρ a y * v1 a y := by
        funext y
        rw [show S1 y = _ from attach_sum_eq_dite T1 (fun a ha =>
          bandWeight ρ a y * ((s₁.coef a).fn sign).value (r1 a ha).representative y)]
        refine Finset.sum_congr rfl ?_
        intro a _
        by_cases ha : a ∈ T1
        · simp [v1, ha, dif_pos ha]
        · simp [v1, ha, dif_neg ha, mul_zero]
      have hS2plain : S2 = fun y => ∑ a ∈ T2, bandWeight ρ a y * v2 a y := by
        funext y
        rw [show S2 y = _ from attach_sum_eq_dite T2 (fun a ha =>
          bandWeight ρ a y * ((s₂.coef a).fn sign).value (r2 a ha).representative y)]
        refine Finset.sum_congr rfl ?_
        intro a _
        by_cases ha : a ∈ T2
        · simp [v2, ha, dif_pos ha]
        · simp [v2, ha, dif_neg ha, mul_zero]
      have hsquare : ∀ y, S1 y * S2 y = low y + high y := by
        intro y
        rw [congrFun hS1plain y, congrFun hS2plain y]
        simpa [low, high, term, lowPairs, highPairs, pairsAll] using
          square_split (c₀ := c₀) T1 T2 (bandWeight ρ) v1 v2
            (fun a b y => bandWeight_mul ρ a b y) y
      have hTp : ∀ q ∈ pairsAll, q.1 + q.2 ∈ Tp ↔ q.1 + q.2 < c₀ := by
        intro q hq
        constructor
        · intro hin
          exact ((TailSeries.mem_terms (s₁.mul s₂ control) c₀ (q.1 + q.2)).mp hin).2
        · intro hlt
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq
          obtain ⟨hs1, _⟩ := (TailSeries.mem_terms s₁ c₀ q.1).mp h1
          obtain ⟨hs2, _⟩ := (TailSeries.mem_terms s₂ c₀ q.2).mp h2
          exact (TailSeries.mem_terms (s₁.mul s₂ control) c₀ (q.1 + q.2)).mpr
            ⟨Set.mem_image2.mpr ⟨q.1, hs1, q.2, hs2, rfl⟩, hlt⟩
      have hcoef : ∀ a ∈ Tp,
          (fun y =>
            if h : a ∈ Tp then
              bandWeight ρ a y *
                (((s₁.mul s₂ control).coef a).fn sign).value (r a h).representative y
            else 0) =ᶠ[nhds x]
          fun y => bandWeight ρ a y *
            ∑ q ∈ pairsAll.filter (fun q => q.1 + q.2 = a), v1 q.1 y * v2 q.2 y := by
        intro a ha
        have hlt := ((TailSeries.mem_terms (s₁.mul s₂ control) c₀ a).mp ha).2
        let ps := (TailSeries.pairs_finite s₁ s₂ a).toFinset.toList
        have hv1q : ∀ q ∈ ps, ∃ rr : RepresentativeAt ((s₁.coef q.1).fn sign) liftC x,
            ((s₁.coef q.1).fn sign).value rr.representative = v1 q.1 := by
          intro q hq
          have hp := pair_of_list hq
          have hltq := pair_exponents_lt hlt hp
          have hq1 : q.1 ∈ T1 := (TailSeries.mem_terms s₁ c₀ q.1).mpr ⟨hp.1, hltq.1⟩
          refine ⟨r1 q.1 hq1, ?_⟩
          funext y
          simp [v1, dif_pos hq1]
        have hv2q : ∀ q ∈ ps, ∃ rr : RepresentativeAt ((s₂.coef q.2).fn sign) liftC x,
            ((s₂.coef q.2).fn sign).value rr.representative = v2 q.2 := by
          intro q hq
          have hp := pair_of_list hq
          have hltq := pair_exponents_lt hlt hp
          have hq2 : q.2 ∈ T2 := (TailSeries.mem_terms s₂ c₀ q.2).mpr ⟨hp.2.1, hltq.2⟩
          refine ⟨r2 q.2 hq2, ?_⟩
          funext y
          simp [v2, dif_pos hq2]
        have hev := productCoef_eventually_fiber s₁ s₂ control hlt sign v1 v2 hv1q hv2q (r a ha)
        have hplain :
            (fun y =>
              if h : a ∈ Tp then
                bandWeight ρ a y *
                  (((s₁.mul s₂ control).coef a).fn sign).value (r a h).representative y
              else 0) =
            fun y => bandWeight ρ a y *
              (((s₁.mul s₂ control).coef a).fn sign).value (r a ha).representative y := by
          funext y
          rw [dif_pos ha]
        exact (EventuallyEq.of_eq hplain).trans
          (EventuallyEq.mul_left (f₃ := bandWeight ρ a) hev)
      have hSprodDite : Sprod = fun y => ∑ a ∈ Tp,
          if h : a ∈ Tp then
            bandWeight ρ a y *
              (((s₁.mul s₂ control).coef a).fn sign).value (r a h).representative y
          else 0 := by
        funext y
        exact attach_sum_eq_dite Tp (fun a ha =>
          bandWeight ρ a y *
            (((s₁.mul s₂ control).coef a).fn sign).value (r a ha).representative y)
      have hlowEq : (fun y => ∑ a ∈ Tp, bandWeight ρ a y *
          ∑ q ∈ pairsAll.filter (fun q => q.1 + q.2 = a), v1 q.1 y * v2 q.2 y) = low := by
        funext y
        have hnum := fiber_sum_eq_low T1 T2 Tp hTp (fun a => bandWeight ρ a y)
          (fun q => v1 q.1 y * v2 q.2 y)
        simpa [low, term, lowPairs, pairsAll, mul_assoc] using hnum
      have hSprodEv : Sprod =ᶠ[nhds x] low :=
        (EventuallyEq.of_eq hSprodDite).trans
          ((sum_fn_eventuallyEq hcoef).trans (EventuallyEq.of_eq hlowEq))
      have hgap : (fun y => S1 y * S2 y - Sprod y) =ᶠ[nhds x] high := by
        have hS12 : (fun y => S1 y * S2 y) = fun y => low y + high y := by
          funext y
          exact hsquare y
        refine ((EventuallyEq.of_eq hS12).sub hSprodEv).trans ?_
        refine EventuallyEq.of_eq ?_
        funext y
        simp only [Pi.sub_apply]
        exact add_sub_cancel_left (low y) (high y)
      have hgoal : (fun y => g₁ mem sign z y * g₂ mem sign z y - Sprod y) =ᶠ[nhds x]
          fun y => (g₁ mem sign z y - S1 y) * g₂ mem sign z y +
            S1 y * (g₂ mem sign z y - S2 y) + high y := by
        have hid : (fun y => g₁ mem sign z y * g₂ mem sign z y - Sprod y) =
            fun y => (g₁ mem sign z y - S1 y) * g₂ mem sign z y +
              S1 y * (g₂ mem sign z y - S2 y) + (S1 y * S2 y - Sprod y) := by
          funext y
          ring
        exact (EventuallyEq.of_eq hid).trans
          ((EventuallyEq.refl (nhds x) (fun y => (g₁ mem sign z y - S1 y) * g₂ mem sign z y +
            S1 y * (g₂ mem sign z y - S2 y))).add hgap)
      obtain ⟨U1, hU1, hx1, hg1⟩ := h₁.smooth mem sign z hz
      obtain ⟨U2, hU2, hx2, hg2⟩ := h₂.smooth mem sign z hz
      let logDom := (C.logarithm sign i i).domain ρ.representative
      let dom1 : ℝ → Set (ComplexSpace (n + k)) := fun a =>
        if h : a ∈ T1 then ((s₁.coef a).fn sign).domain (r1 a h).representative else Set.univ
      let dom2 : ℝ → Set (ComplexSpace (n + k)) := fun a =>
        if h : a ∈ T2 then ((s₂.coef a).fn sign).domain (r2 a h).representative else Set.univ
      let I1 := ⋂ a ∈ (T1 : Set ℝ), dom1 a
      let I2 := ⋂ a ∈ (T2 : Set ℝ), dom2 a
      let D := ((U1 ∩ U2) ∩ logDom) ∩ I1 ∩ I2
      have hdom1 : ∀ a ∈ T1, IsOpen (dom1 a) := by
        intro a ha
        simp only [dom1, dif_pos ha]
        exact ((s₁.coef a).fn sign).domain_open _
      have hdom2 : ∀ a ∈ T2, IsOpen (dom2 a) := by
        intro a ha
        simp only [dom2, dif_pos ha]
        exact ((s₂.coef a).fn sign).domain_open _
      have hDopen : IsOpen D :=
        ((((hU1.inter hU2).inter ((C.logarithm sign i i).domain_open _)).inter
          (isOpen_finset_biInter T1 dom1 hdom1)).inter (isOpen_finset_biInter T2 dom2 hdom2))
      have hxI1 : x ∈ I1 := Set.mem_biInter fun a ha => by
        have ha' : a ∈ T1 := Finset.mem_coe.mp ha
        unfold dom1
        rw [dif_pos ha']
        exact (r1 a ha').contains
      have hxI2 : x ∈ I2 := Set.mem_biInter fun a ha => by
        have ha' : a ∈ T2 := Finset.mem_coe.mp ha
        unfold dom2
        rw [dif_pos ha']
        exact (r2 a ha').contains
      have hxD : x ∈ D := ⟨⟨⟨⟨hx1, hx2⟩, ρ.contains⟩, hxI1⟩, hxI2⟩
      have hDU1 : D ⊆ U1 := fun _ hy => hy.1.1.1.1
      have hDU2 : D ⊆ U2 := fun _ hy => hy.1.1.1.2
      have hDlog : D ⊆ logDom := fun _ hy => hy.1.1.2
      have hDI1 : D ⊆ I1 := fun _ hy => hy.1.2
      have hv1cd : ∀ a ∈ T1, ContDiffOn ℝ (⊤ : ℕ∞) (v1 a) D := by
        intro a ha
        have hv : v1 a = ((s₁.coef a).fn sign).value (r1 a ha).representative := by
          funext y
          simp [v1, dif_pos ha]
        rw [hv]
        refine (((s₁.coef a).fn sign).smooth _).mono ?_
        intro y hy
        have hym : y ∈ dom1 a :=
          Set.biInter_subset_of_mem (t := dom1) (Finset.mem_coe.mpr ha) (hDI1 hy)
        unfold dom1 at hym
        rw [dif_pos ha] at hym
        exact hym
      have hv2cd : ∀ a ∈ T2, ContDiffOn ℝ (⊤ : ℕ∞) (v2 a) D := by
        intro a ha
        have hv : v2 a = ((s₂.coef a).fn sign).value (r2 a ha).representative := by
          funext y
          simp [v2, dif_pos ha]
        rw [hv]
        refine (((s₂.coef a).fn sign).smooth _).mono ?_
        intro y hy
        have hyd : y ∈ dom2 a :=
          Set.biInter_subset_of_mem (t := dom2) (Finset.mem_coe.mpr ha) hy.2
        unfold dom2 at hyd
        rw [dif_pos ha] at hyd
        exact hyd
      have hS1cd : ContDiffOn ℝ (⊤ : ℕ∞) S1 D := by
        rw [hS1plain]
        refine ContDiffOn.sum ?_
        intro a ha
        exact ((bandWeight_contDiffOn ρ a).mono hDlog).mul (hv1cd a ha)
      have hS2cd : ContDiffOn ℝ (⊤ : ℕ∞) S2 D := by
        rw [hS2plain]
        refine ContDiffOn.sum ?_
        intro a ha
        exact ((bandWeight_contDiffOn ρ a).mono hDlog).mul (hv2cd a ha)
      have hY := (fringe_scale_re_pos hz).le
      have hb1rem := approx_jet h₁ hc₀ hz hr1c ρ r1
      have hb2rem := approx_jet h₂ hc₀ hz hr2c ρ r2
      have hb1fun := approx_zero_jet h₁ hc hz hr1f ρ
      have hb2fun := approx_zero_jet h₂ hc hz hr2f ρ
      have hK1r := const_nonneg_of_jet (Real.exp_pos _) hb1rem
      have hK2r := const_nonneg_of_jet (Real.exp_pos _) hb2rem
      have hK1f := const_nonneg_of_jet (Real.exp_pos _) hb1fun
      have hK2f := const_nonneg_of_jet (Real.exp_pos _) hb2fun
      have hp1cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => g₁ mem sign z y - S1 y) D :=
        (hg1.mono hDU1).sub hS1cd
      have hp2cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => g₂ mem sign z y - S2 y) D :=
        (hg2.mono hDU2).sub hS2cd
      have hp1 := jetBound_mul hDopen hp1cd (hg2.mono hDU2) hxD hb1rem hb2fun
      have hS1jb : JetBound S1 x N
          (K1f * Real.exp (η₁ * Y) + K1r * Real.exp (-(c₀ - η₁) * Y)) := by
        have hsub := jetBound_sub hDopen (hg1.mono hDU1) hp1cd hxD hb1fun hb1rem
        have hfun : (fun y => g₁ mem sign z y - (g₁ mem sign z y - S1 y)) = S1 := by
          funext y
          ring
        exact JetBound.of_eq hfun hsub
      have hp2 := jetBound_mul hDopen hS1cd hp2cd hxD hS1jb hb2rem
      have hv1jb : ∀ a ∈ T1, JetBound (v1 a) x N
          (exponentGrowth h₁ a * Real.exp (η₁ * Y)) := by
        intro a ha
        have hs := ((TailSeries.mem_terms s₁ c₀ a).mp ha).1
        have hlt := lt_of_lt_of_le ((TailSeries.mem_terms s₁ c₀ a).mp ha).2 hc₀
        have hb := exponentGrowth_jet h₁ hs hlt hz (hrE1 a ha) (r1 a ha)
        have hv : ((s₁.coef a).fn sign).value (r1 a ha).representative = v1 a := by
          funext y
          simp [v1, dif_pos ha]
        exact JetBound.of_eq hv hb
      have hv2jb : ∀ a ∈ T2, JetBound (v2 a) x N
          (exponentGrowth h₂ a * Real.exp (η₂ * Y)) := by
        intro a ha
        have hs := ((TailSeries.mem_terms s₂ c₀ a).mp ha).1
        have hlt := lt_of_lt_of_le ((TailSeries.mem_terms s₂ c₀ a).mp ha).2 hc₀
        have hb := exponentGrowth_jet h₂ hs hlt hz (hrE2 a ha) (r2 a ha)
        have hv : ((s₂.coef a).fn sign).value (r2 a ha).representative = v2 a := by
          funext y
          simp [v2, dif_pos ha]
        exact JetBound.of_eq hv hb
      have hWjb : ∀ a : ℝ, JetBound (bandWeight ρ a) x N
          (weightPref F i B0 N a * Real.exp (-(a - δ) * Y)) :=
        fun a => bandWeight_jetBound B N hδ hNW hz hrB hrL ρ a
      have htermcd : ∀ q ∈ highPairs, ContDiffOn ℝ (⊤ : ℕ∞) (term q) D := by
        intro q hq
        have hq1 : q.1 ∈ T1 := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
        have hq2 : q.2 ∈ T2 := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
        have hWcd := (bandWeight_contDiffOn ρ (q.1 + q.2)).mono hDlog
        simpa [term] using ((hWcd.mul (hv1cd q.1 hq1)).mul (hv2cd q.2 hq2))
      have htermjb : ∀ q ∈ highPairs, JetBound (term q) x N (Cq q * targetE) := by
        intro q hq
        have hq1 : q.1 ∈ T1 := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
        have hq2 : q.2 ∈ T2 := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
        have ha : c₀ ≤ q.1 + q.2 := (Finset.mem_filter.mp hq).2
        let a := q.1 + q.2
        have hcdW := (bandWeight_contDiffOn ρ a).mono hDlog
        have hmul1 := jetBound_mul hDopen hcdW (hv1cd q.1 hq1) hxD (hWjb a) (hv1jb q.1 hq1)
        have hmul2 := jetBound_mul hDopen (hcdW.mul (hv1cd q.1 hq1)) (hv2cd q.2 hq2) hxD
          hmul1 (hv2jb q.2 hq2)
        have hG1 := const_nonneg_of_jet (Real.exp_pos _) (hv1jb q.1 hq1)
        have hG2 := const_nonneg_of_jet (Real.exp_pos _) (hv2jb q.2 hq2)
        have hCnn : 0 ≤ Cq q :=
          mul_nonneg (mul_nonneg (mul_nonneg
            (mul_nonneg (pow_nonneg (by norm_num) N) (pow_nonneg (by norm_num) N))
            (weightPref_nonneg B0 N a)) hG1) hG2
        have hcomb := weight_exp_combine (weightPref F i B0 N a) (exponentGrowth h₁ q.1)
          (exponentGrowth h₂ q.2) a δ η₁ η₂ Y N
        have hloose : (2 : ℝ) ^ N *
            ((2 : ℝ) ^ N * (weightPref F i B0 N a * Real.exp (-(a - δ) * Y)) *
              (exponentGrowth h₁ q.1 * Real.exp (η₁ * Y))) *
            (exponentGrowth h₂ q.2 * Real.exp (η₂ * Y)) ≤ Cq q * targetE := by
          rw [hcomb]
          have hexp' : Real.exp (-(a - δ - η₁ - η₂) * Y) ≤ targetE :=
            (exp_high_le_target ha hY).trans (le_of_eq exp_shift_target)
          simpa [Cq, a] using mul_le_mul_of_nonneg_left hexp' hCnn
        simpa [term] using hmul2.mono hloose
      have hhighcd : ContDiffOn ℝ (⊤ : ℕ∞) high D := by
        rw [show high = fun y => ∑ q ∈ highPairs, term q y from rfl]
        exact ContDiffOn.sum htermcd
      have hhigh : JetBound high x N (Phigh * targetE) := by
        have hsum := jetBound_finset_sum hDopen htermcd hxD htermjb
        have hconst : ∑ q ∈ highPairs, Cq q * targetE = Phigh * targetE := by
          simpa [Phigh] using (Finset.sum_mul highPairs Cq targetE).symm
        simpa [high] using hsum.mono (le_of_eq hconst)
      have hP1nn : 0 ≤ P1 := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) N) hK1r) hK2f
      have hP2ann : 0 ≤ P2a := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) N) hK1f) hK2r
      have hP2bnn : 0 ≤ P2b := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) N) hK1r) hK2r
      have hle1 : (2 : ℝ) ^ N * (K1r * Real.exp (-(c₀ - η₁) * Y)) * (K2f * Real.exp (η₂ * Y)) ≤
          P1 * targetE := by
        rw [exp_mul_combine]
        have hsum : -(c₀ - η₁) * Y + η₂ * Y = -(c₀ - η₁ - η₂) * Y := by ring
        rw [hsum]
        have hexp : Real.exp (-(c₀ - η₁ - η₂) * Y) ≤ targetE :=
          (exp_gap_le_target hδ.le hY).trans (le_of_eq exp_shift_target)
        simpa [P1] using mul_le_mul_of_nonneg_left hexp hP1nn
      have hle2 : (2 : ℝ) ^ N *
          (K1f * Real.exp (η₁ * Y) + K1r * Real.exp (-(c₀ - η₁) * Y)) *
          (K2r * Real.exp (-(c₀ - η₂) * Y)) ≤ (P2a + P2b) * targetE := by
        have hdist : (2 : ℝ) ^ N *
            (K1f * Real.exp (η₁ * Y) + K1r * Real.exp (-(c₀ - η₁) * Y)) *
            (K2r * Real.exp (-(c₀ - η₂) * Y)) =
            (2 : ℝ) ^ N * (K1f * Real.exp (η₁ * Y)) * (K2r * Real.exp (-(c₀ - η₂) * Y)) +
            (2 : ℝ) ^ N * (K1r * Real.exp (-(c₀ - η₁) * Y)) *
              (K2r * Real.exp (-(c₀ - η₂) * Y)) := by ring
        rw [hdist]
        have hA : (2 : ℝ) ^ N * (K1f * Real.exp (η₁ * Y)) * (K2r * Real.exp (-(c₀ - η₂) * Y)) ≤
            P2a * targetE := by
          rw [exp_mul_combine]
          have hsum : η₁ * Y + -(c₀ - η₂) * Y = -(c₀ - η₁ - η₂) * Y := by ring
          rw [hsum]
          have hexp : Real.exp (-(c₀ - η₁ - η₂) * Y) ≤ targetE :=
            (exp_gap_le_target hδ.le hY).trans (le_of_eq exp_shift_target)
          simpa [P2a] using mul_le_mul_of_nonneg_left hexp hP2ann
        have hB : (2 : ℝ) ^ N * (K1r * Real.exp (-(c₀ - η₁) * Y)) *
            (K2r * Real.exp (-(c₀ - η₂) * Y)) ≤ P2b * targetE := by
          rw [exp_mul_combine]
          have hsum : -(c₀ - η₁) * Y + -(c₀ - η₂) * Y = -(2 * c₀ - η₁ - η₂) * Y := by ring
          rw [hsum]
          have hexp : Real.exp (-(2 * c₀ - η₁ - η₂) * Y) ≤ targetE :=
            (exp_double_le_target (le_trans (neg_nonpos.mpr hδ.le) hpos.le) hY).trans
              (le_of_eq exp_shift_target)
          simpa [P2b] using mul_le_mul_of_nonneg_left hexp hP2bnn
        have hsumle := add_le_add hA hB
        have hfactor : P2a * targetE + P2b * targetE = (P2a + P2b) * targetE := by ring
        exact hsumle.trans_eq hfactor
      have hp1' : JetBound (fun y => (g₁ mem sign z y - S1 y) * g₂ mem sign z y) x N
          (P1 * targetE) := hp1.mono hle1
      have hp2' : JetBound (fun y => S1 y * (g₂ mem sign z y - S2 y)) x N
          ((P2a + P2b) * targetE) := hp2.mono hle2
      have hsum12 := jetBound_add hDopen
        ((hp1cd.mul (hg2.mono hDU2))) (hS1cd.mul hp2cd) hxD hp1' hp2'
      have hall := jetBound_add hDopen
        (((hp1cd.mul (hg2.mono hDU2))).add (hS1cd.mul hp2cd)) hhighcd hxD hsum12 hhigh
      have hconst : P1 * targetE + (P2a + P2b) * targetE + Phigh * targetE = KK * targetE := by
        ring
      have hbound := hall.mono (le_of_eq hconst)
      exact JetBound.of_eventuallyEq hgoal.symm hbound

/- Proof sketch. The coefficient of `s₁.mul s₂ control` at `a < c` is `CoefTail.sum` over the finite pairs
`(a₁, a₂)` with `a₁ + a₂ = a` of the casts of the products; both `a_j ≤ a < c` (supports are
nonnegative), so representatives are folds of `AddRep`s of products of factor
representatives, with value the sum of products; growth `#pairs * 2^N G₁ G₂ e^{(η₁+η₂)Y}`.
Remainder at a cutoff `c₀ ≤ c`, with `S_j = ∑_{a<c₀} W^a c_{j,a}`:
`g₁ g₂ - ∑_{a<c₀} W^a ∑ c₁ c₂ = (g₁ - S₁) g₂ + S₁ (g₂ - S₂) + ∑_{a₁,a₂<c₀, a₁+a₂≥c₀} W^{a₁+a₂} c₁ c₂`
(`W^{a₁} W^{a₂} = W^{a₁+a₂}` pointwise). `g₂` grows like `e^{η₂ Y}` (its `approx` at the cutoff
`0`, which has no terms), the weight jets lose at most `δ/2`, so every piece is at most a
constant times `exp(-(c₀ - η₁ - η₂ - δ) Y)` (use `Y ≥ 1`).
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
/-- The product of two band approximations approximates the product series, with the
sum of the losses and any further positive loss.
Source: 04-calculus.tex:245–313,407–429. -/
theorem BandApprox.mul {g₁ g₂ : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s₁ s₂ : TailSeries C D i hi} {N : ℕ} {η₁ η₂ δ c : ℝ}
    (h₁ : BandApprox A E g₁ s₁ N η₁ c) (h₂ : BandApprox A E g₂ s₂ N η₂ c)
    (B : DifferentiatedPacketBounds A E)
    (hNW : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ W.derivatives)
    (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (hδ : 0 < δ) (hc : 0 ≤ c)
    (control : s₁.ProductControl s₂) :
    BandApprox A E (fun a sign z y => g₁ a sign z y * g₂ a sign z y) (s₁.mul s₂ control) N
      (η₁ + η₂ + δ) c := by
  constructor
  · exact mul_smooth h₁ h₂
  · exact mul_reps control h₁ h₂
  · exact mul_coef_growth control h₁ h₂ hδ
  · exact mul_approx control h₁ h₂ B hNW hδ hc

end Hilbert16.OwningSymbols
