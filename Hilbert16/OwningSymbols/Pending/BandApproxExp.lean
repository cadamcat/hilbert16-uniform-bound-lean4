import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.ExponentialMonomial.Pending.ExpJetFormLength
import Hilbert16.ExponentialMonomial.Pending.ExpJetFormShape
import Hilbert16.ExponentialMonomial.Pending.JetBoundAdd
import Hilbert16.ExponentialMonomial.Pending.JetBoundConst
import Hilbert16.ExponentialMonomial.Pending.JetBoundMul
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.BandApproxAdd
import Hilbert16.OwningSymbols.Pending.BandApproxCongr
import Hilbert16.OwningSymbols.Pending.BandApproxMul
import Hilbert16.OwningSymbols.Pending.BandApproxScale
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.AmbientJetBounds
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-!
# Exponentials of band approximations of positive order

Source: 04-calculus.tex:315–354.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}

section PrivateInfrastructure

/-! ### Representatives of sums and products of lifted functions -/

private theorem repOf_fn_eq {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g)
    {t : Tag} {x : ComplexSpace d} (r : RepresentativeAt f t x) :
    ∃ s : RepresentativeAt g t x,
      g.value s.representative = f.value r.representative := by
  subst h
  exact ⟨r, rfl⟩

private theorem nonempty_repOf_fn_eq {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g)
    {t : Tag} {x : ComplexSpace d} (hf : Nonempty (RepresentativeAt f t x)) :
    Nonempty (RepresentativeAt g t x) := by
  obtain ⟨r⟩ := hf
  obtain ⟨s, _⟩ := repOf_fn_eq h r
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

private theorem addRepAt_value {d : ℕ} {F G : LiftedFunction Tag d} {lift : Tag}
    {x : ComplexSpace d} (rF : RepresentativeAt F lift x) (rG : RepresentativeAt G lift x)
    (y : ComplexSpace d) :
    (liftedAdd F G).value (addRepAt rF rG).representative y =
      F.value rF.representative y + G.value rG.representative y := rfl

private theorem mulRepAt_value {d : ℕ} {F G : LiftedFunction Tag d} {lift : Tag}
    {x : ComplexSpace d} (rF : RepresentativeAt F lift x) (rG : RepresentativeAt G lift x)
    (y : ComplexSpace d) :
    (liftedMul F G).value (mulRepAt rF rG).representative y =
      F.value rF.representative y * G.value rG.representative y := rfl

private theorem coefTail_add_fn {p : Fin m} {π : Space p.val} (x y : CoefTail C D p π) :
    (x.add y).fn = fun sign => liftedAdd (x.fn sign) (y.fn sign) := rfl

private theorem coefTail_mul_fn {p : Fin m} {π π' : Space p.val}
    (x : CoefTail C D p π) (y : CoefTail C D p π')
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (control : IndependentDerivatives.TailProductControl x.tail y.tail) :
    (x.mul y hπ hπ' control).fn = fun sign => liftedMul (x.fn sign) (y.fn sign) := rfl

private theorem coefTail_zero_fn {p : Fin m} {π : Space p.val} :
    (CoefTail.zero C D p π).fn = fun _ => liftedConstant Tag (n + k) 0 := rfl

private theorem coefTail_const_fn {p : Fin m} {π : Space p.val} (c0 : ℂ) :
    (CoefTail.const C D p π c0).fn = fun _ => liftedConstant Tag (n + k) c0 := rfl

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

/-- Every jet of the value of any representative of a constant lifted
function is bounded by the norm of the constant. -/
private theorem jetBound_of_liftedConstant {d : ℕ} (c0 : ℂ) (t : Tag) (x : ComplexSpace d)
    (N : ℕ) (r : RepresentativeAt (liftedConstant Tag d c0) t x) :
    JetBound ((liftedConstant Tag d c0).value r.representative) x N ‖c0‖ :=
  jetBound_const c0 x N

/-- Jets of the value of any representative of a lifted sum are bounded by
the sum of the factor bounds: the value is pointwise the sum on the
representative's domain. -/
private theorem jetBound_of_liftedAdd {d : ℕ} {F G : LiftedFunction Tag d} {t : Tag}
    {x : ComplexSpace d} {N : ℕ} {A B : ℝ}
    (hF : ∀ r : RepresentativeAt F t x, JetBound (F.value r.representative) x N A)
    (hG : ∀ r : RepresentativeAt G t x, JetBound (G.value r.representative) x N B)
    (r : RepresentativeAt (liftedAdd F G) t x) :
    JetBound ((liftedAdd F G).value r.representative) x N (A + B) :=
  jetBound_add ((liftedAdd F G).domain_open r.representative)
    ((F.smooth r.representative.repF).mono Set.inter_subset_left)
    ((G.smooth r.representative.repG).mono Set.inter_subset_right)
    r.contains
    (hF ⟨r.representative.repF, r.contains.1, r.representative.coherentF.trans r.same_lift⟩)
    (hG ⟨r.representative.repG, r.contains.2, r.representative.coherentG.trans r.same_lift⟩)

/-- Jets of the value of any representative of a lifted product are bounded
by `2^N` times the product of the factor bounds. -/
private theorem jetBound_of_liftedMul {d : ℕ} {F G : LiftedFunction Tag d} {t : Tag}
    {x : ComplexSpace d} {N : ℕ} {A B : ℝ}
    (hF : ∀ r : RepresentativeAt F t x, JetBound (F.value r.representative) x N A)
    (hG : ∀ r : RepresentativeAt G t x, JetBound (G.value r.representative) x N B)
    (r : RepresentativeAt (liftedMul F G) t x) :
    JetBound ((liftedMul F G).value r.representative) x N ((2 : ℝ) ^ N * A * B) :=
  jetBound_mul ((liftedMul F G).domain_open r.representative)
    ((F.smooth r.representative.repF).mono Set.inter_subset_left)
    ((G.smooth r.representative.repG).mono Set.inter_subset_right)
    r.contains
    (hF ⟨r.representative.repF, r.contains.1, r.representative.coherentF.trans r.same_lift⟩)
    (hG ⟨r.representative.repG, r.contains.2, r.representative.coherentG.trans r.same_lift⟩)

/-- Two representatives of one lifted function at one lift and point agree as
germs. -/
private theorem representative_value_eventuallyEq {d : ℕ} (g : LiftedFunction Tag d)
    {lift : Tag} {x : ComplexSpace d} (r s : RepresentativeAt g lift x) :
    g.value r.representative =ᶠ[nhds x] g.value s.representative := by
  filter_upwards [(g.domain_open r.representative).mem_nhds r.contains,
    (g.domain_open s.representative).mem_nhds s.contains] with y hyr hys
  exact g.overlap r.representative s.representative
    (r.same_lift.trans s.same_lift.symm) ⟨hyr, hys⟩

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
  JetBound.of_eventuallyEq (Filter.EventuallyEq.of_eq h) hf

/-- A nonnegative jet prefactor: the constant in a bound of the form
`K * E` with `E > 0` is nonnegative. -/
private theorem const_nonneg_of_jet {d : ℕ} {f : ComplexSpace d → ℂ} {x : ComplexSpace d}
    {N : ℕ} {K E : ℝ} (hE : 0 < E) (hb : JetBound f x N (K * E)) : 0 ≤ K :=
  (mul_nonneg_iff_of_pos_right hE).mp hb.nonneg

/-- On the owning fringe the band's own scale has positive real part. -/
private theorem fringe_scale_re_pos {mem : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E mem sign i) :
    0 < (((A.test mem).geometry.determination sign i).scale i z).re :=
  (A.test mem).geometry.scale_re_positive (le_refl i) hz.1.1

/-! ### Rate thresholds -/

private def emptyThreshold : RateThreshold m := ⟨[]⟩

private theorem emptyThreshold_family : FamilyThreshold A emptyThreshold := by
  intro e he
  simp [emptyThreshold] at he

private theorem emptyThreshold_ready {P : FreePath F} {u : ℝ} : emptyThreshold.Ready P u := by
  intro e he
  simp [emptyThreshold] at he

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

private theorem sum_nonneg_list {l : List ℝ} (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons]
    exact add_nonneg (h a List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem expRate_mono_const {G α β Y : ℝ} (hG : 0 ≤ G) (hα : α ≤ β) (hY : 0 ≤ Y) :
    G * Real.exp (α * Y) ≤ G * Real.exp (β * Y) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα hY)) hG

/-- A band approximation survives fewer derivatives, a larger loss and a
smaller maximal cutoff. -/
private theorem BandApprox.mono' {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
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
    refine JetBound.mono (expRate_mono_const (const_nonneg_of_jet (Real.exp_pos _) hj) hη hY.le)
      (JetBound.of_le hN hj)
  · intro c₀ hc₀
    obtain ⟨K, Hθ, hFam, hrest⟩ := h.approx c₀ (hc₀.trans hc)
    refine ⟨K, Hθ, hFam, ?_⟩
    intro a sign z hz hready ρ reps
    have hj := hrest a sign z hz hready ρ reps
    have hY := fringe_scale_re_pos hz
    have hrate : -(c₀ - η) ≤ -(c₀ - η') := by linarith
    refine JetBound.mono (expRate_mono_const (const_nonneg_of_jet (Real.exp_pos _) hj) hrate hY.le)
      (JetBound.of_le hN hj)

/-! ### Coefficient growth read off one approximation -/

open Classical in
private def exponentGrowth
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) (a : ℝ) : ℝ :=
  if ha : a ∈ s.support ∧ a < cmax then (h.coef_growth a ha.1 ha.2).choose else 0

open Classical in
private def exponentThreshold
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) (a : ℝ) : RateThreshold m :=
  if ha : a ∈ s.support ∧ a < cmax then (h.coef_growth a ha.1 ha.2).choose_spec.choose
  else emptyThreshold

private theorem exponentThreshold_family
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) (a : ℝ) :
    FamilyThreshold A (exponentThreshold h a) := by
  unfold exponentThreshold
  split_ifs with ha
  · exact (h.coef_growth a ha.1 ha.2).choose_spec.choose_spec.1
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
  have hcond : a ∈ s.support ∧ a < cmax := ⟨ha, hlt⟩
  rw [show exponentGrowth h a = (h.coef_growth a ha hlt).choose by
    unfold exponentGrowth; rw [dif_pos hcond]]
  rw [show (exponentThreshold h a).Ready (A.test mem).path z.re ↔
      ((h.coef_growth a ha hlt).choose_spec.choose).Ready (A.test mem).path z.re from
    by unfold exponentThreshold; rw [dif_pos hcond]] at hr
  exact (h.coef_growth a ha hlt).choose_spec.choose_spec.2 mem sign z hz hr r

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

/-! ### Approximation data read off one approximation -/

private def approxConst
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) (c₀ : ℝ) (hc₀ : c₀ ≤ cmax) : ℝ :=
  (h.approx c₀ hc₀).choose

private def approxThreshold
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) (c₀ : ℝ) (hc₀ : c₀ ≤ cmax) : RateThreshold m :=
  (h.approx c₀ hc₀).choose_spec.choose

private theorem approxThreshold_family
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) (c₀ : ℝ) (hc₀ : c₀ ≤ cmax) :
    FamilyThreshold A (approxThreshold h c₀ hc₀) :=
  (h.approx c₀ hc₀).choose_spec.choose_spec.1

private theorem approx_jet
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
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

private theorem terms_sum_zero_of_empty (s : TailSeries C D i hi) {c₀ : ℝ} (hT : s.terms c₀ = ∅)
    {M : Type} [AddCommMonoid M] (f : {x // x ∈ s.terms c₀} → M) :
    ∑ x ∈ (s.terms c₀).attach, f x = 0 := by
  have hno : ∀ x : {x // x ∈ s.terms c₀}, False := by
    intro x
    rw [hT] at x
    exact Finset.notMem_empty x.1 x.2
  refine Finset.sum_eq_zero ?_
  intro x _
  exact (hno x).elim

/-- At a cutoff below every support element the approximation reduces to a
bound on the jets of the function itself. -/
private theorem approx_jet_of_terms_empty
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η cmax : ℝ}
    (h : BandApprox A E g s N η cmax) {c₀ : ℝ} (hc₀ : c₀ ≤ cmax)
    (hT : s.terms c₀ = ∅) {mem : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E mem sign i)
    (hr : (approxThreshold h c₀ hc₀).Ready (A.test mem).path z.re)
    (ρ : RepresentativeAt (C.logarithm sign i i) ((E mem).lift sign i) ((A.test mem).input z)) :
    JetBound (g mem sign z) ((A.test mem).input z) N
      (approxConst h c₀ hc₀ * Real.exp (-(c₀ - η) *
        (((A.test mem).geometry.determination sign i).scale i z).re)) := by
  let r0 : ∀ c' ∈ s.terms c₀, RepresentativeAt ((s.coef c').fn sign)
      ((E mem).lift sign ⟨i.val + 1, hi⟩) ((A.test mem).input z) :=
    fun c' hc' => by
      have hc'' : c' ∈ (∅ : Finset ℝ) := by simpa [hT] using hc'
      exact (Finset.notMem_empty c' hc'').elim
  have hb := approx_jet h hc₀ hz hr ρ r0
  have hfun : (fun y => g mem sign z y - ∑ c' ∈ (s.terms c₀).attach,
      bandWeight ρ c'.1 y * ((s.coef c'.1).fn sign).value (r0 c'.1 c'.2).representative y) =
      g mem sign z := by
    funext y
    have hzero := terms_sum_zero_of_empty s hT
      (fun c' : {x // x ∈ s.terms c₀} =>
        bandWeight ρ c'.1 y * ((s.coef c'.1).fn sign).value (r0 c'.1 c'.2).representative y)
    rw [hzero]
    simp
  exact JetBound.of_eq hfun hb

end PrivateInfrastructure

section TaylorRemainder

/-! ### Private Taylor-remainder word formula

The exact finite Faà formula for the independent jets of
`Complex.exp ∘ f - exponentialTaylor N ∘ f`, reassembled locally so that the
per-term bound may use a uniform cap instead of the smallness `δ ≤ 1`.
The normal form `expJetForm` and its shape lemmas come from
`PacketCalculus.OutputEstimates` and `ExponentialMonomial` already. -/

variable {d : ℕ}

/-- One Faà term retains the Taylor defect at the number of outer derivatives. -/
private def expRemJetTerm (N : ℕ) (f : ComplexSpace d → ℂ)
    (p : ℂ × List (List (ComplexDerivativeSlot d))) (x : ComplexSpace d) : ℂ :=
  p.1 * ((p.2.map fun u => complexIndependentJet u f x).prod) *
    (Complex.exp (f x) - exponentialTaylor (N - p.2.length) (f x))

/-- Evaluate a finite Faà list with the outer Taylor defects left in place. -/
private def expRemJetEval
    (terms : List (ℂ × List (List (ComplexDerivativeSlot d))))
    (N : ℕ) (f : ComplexSpace d → ℂ) (x : ComplexSpace d) : ℂ :=
  (terms.map fun p => expRemJetTerm N f p x).sum

private theorem expJetSplit_mem_length_eq (slot : ComplexDerivativeSlot d)
    (us : List (List (ComplexDerivativeSlot d)))
    {vs : List (List (ComplexDerivativeSlot d))}
    (hvs : vs ∈ expJetSplit slot us) : vs.length = us.length := by
  induction us generalizing vs with
  | nil => simp [expJetSplit] at hvs
  | cons u us ih =>
      simp only [expJetSplit, List.mem_cons, List.mem_map] at hvs
      rcases hvs with rfl | ⟨rest, hrest, rfl⟩
      · simp
      · simp [ih (vs := rest) hrest]

private theorem fderiv_jetProduct_slot {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (slot : ComplexDerivativeSlot d) (us : List (List (ComplexDerivativeSlot d)))
    {x : ComplexSpace d} (hx : x ∈ U) :
    fderiv ℝ (fun y => ((us.map fun u => complexIndependentJet u f y).prod)) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1)) =
      ((expJetSplit slot us).map fun vs =>
        (vs.map fun u => complexIndependentJet u f x).prod).sum := by
  have hj : ∀ u y, y ∈ U → DifferentiableAt ℝ (complexIndependentJet u f) y := by
    intro u y hy
    exact ((independentJet_smooth hU hf u).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  induction us with
  | nil => simp [expJetSplit]
  | cons u us ih =>
      have hJu : DifferentiableAt ℝ (complexIndependentJet u f) x := hj u x hx
      have hRest : DifferentiableAt ℝ
          (fun y => ((us.map fun u => complexIndependentJet u f y).prod)) x :=
        differentiableAt_list_prod_single us f x (fun v hv => hj v x hx)
      have hfun : (fun y => (((u :: us).map fun v => complexIndependentJet v f y).prod)) =
          (fun y => complexIndependentJet u f y *
            ((us.map fun v => complexIndependentJet v f y).prod)) := by
        funext y
        simp only [List.map_cons, List.prod_cons]
      have hhead : fderiv ℝ (fun y => complexIndependentJet u f y) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1)) =
          complexIndependentJet (slot :: u) f x := rfl
      rw [hfun, fderiv_mul_pair _ _ x _ hJu hRest, hhead, ih]
      simp only [expJetSplit, List.map_cons, List.map_map, List.prod_cons, Function.comp_def]
      simp only [List.sum_cons]
      rw [← list_sum_map_mul_left]

set_option maxHeartbeats 4000000 in
private theorem expRemJetEval_slot {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (slot : ComplexDerivativeSlot d) (word : List (ComplexDerivativeSlot d))
    (N : ℕ) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet [slot]
      (fun y => expRemJetEval (expJetForm word) N f y) x =
      expRemJetEval (expJetForm (slot :: word)) N f x := by
  let term : ℂ × List (List (ComplexDerivativeSlot d)) → ComplexSpace d → ℂ :=
    fun p y => expRemJetTerm N f p y
  let branch : ℂ × List (List (ComplexDerivativeSlot d)) →
      List (ℂ × List (List (ComplexDerivativeSlot d))) := fun p =>
    ((expJetSplit slot p.2).map fun vs => (p.1, vs)) ++ [(p.1, p.2 ++ [[slot]])]
  have hterm_diff : ∀ p ∈ expJetForm word, DifferentiableAt ℝ (term p) x := by
    intro ⟨c, us⟩ hp
    have hterm_eq : term (c, us) = fun y =>
        c * (((us.map fun u => complexIndependentJet u f y).prod) *
          (Complex.exp (f y) - exponentialTaylor (N - us.length) (f y))) := by
      funext y
      change c * ((us.map fun u => complexIndependentJet u f y).prod) *
          (Complex.exp (f y) - exponentialTaylor (N - us.length) (f y)) = _
      ring
    rw [hterm_eq]
    apply DifferentiableAt.const_mul
    have hP : DifferentiableAt ℝ
        (fun y => ((us.map fun u => complexIndependentJet u f y).prod)) x :=
      differentiableAt_list_prod_single us f x (fun u _ =>
        ((independentJet_smooth hU hf u).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    have hR : DifferentiableAt ℝ
        (fun y => Complex.exp (f y) - exponentialTaylor (N - us.length) (f y)) x := by
      have hRcont : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => Complex.exp (f y) - exponentialTaylor (N - us.length) (f y)) U :=
        hf.cexp.sub (exponentialTaylor_smooth hf (N - us.length))
      exact (hRcont.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    exact hP.mul hR
  change fderiv ℝ (fun y => ((expJetForm word).map fun p => term p y).sum) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1)) =
    ((expJetForm (slot :: word)).map fun p => term p x).sum
  rw [fderiv_list_sum_indexed (expJetForm word) term x
    (Pi.single slot.1 (if slot.2 then Complex.I else 1)) hterm_diff]
  have hstep : ∀ p ∈ expJetForm word,
      fderiv ℝ (term p) x (Pi.single slot.1 (if slot.2 then Complex.I else 1)) =
        ((branch p).map fun q => term q x).sum := by
    intro ⟨c, us⟩ hp
    let k := N - us.length
    let P : ComplexSpace d → ℂ := fun y =>
      ((us.map fun u => complexIndependentJet u f y).prod)
    let R : ComplexSpace d → ℂ := fun y => Complex.exp (f y) - exponentialTaylor k (f y)
    have hfun : term (c, us) = fun y => c * (P y * R y) := by
      funext y
      change c * ((us.map fun u => complexIndependentJet u f y).prod) *
          (Complex.exp (f y) - exponentialTaylor (N - us.length) (f y)) = _
      rw [show N - us.length = k from rfl]
      ring
    have hP : DifferentiableAt ℝ P x :=
      differentiableAt_list_prod_single us f x (fun u _ =>
        ((independentJet_smooth hU hf u).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    have hR : DifferentiableAt ℝ R x := by
      have hRcont : ContDiffOn ℝ (⊤ : ℕ∞) R U := by
        dsimp [R, k]
        exact hf.cexp.sub (exponentialTaylor_smooth hf (N - us.length))
      exact (hRcont.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hmul := fderiv_mul_pair P R x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1)) hP hR
    have hPderiv := fderiv_jetProduct_slot hU hf slot us hx
    have hRderiv := independentJet_exp_sub_taylor_slot hU hf slot hx k
    have hpieceLen : ∀ vs ∈ expJetSplit slot us, vs.length = us.length :=
      fun vs hvs => expJetSplit_mem_length_eq slot us hvs
    have hdecr : (N - us.length) - 1 = N - (us.length + 1) := by omega
    have hsplit : ((expJetSplit slot us).map fun vs =>
        expRemJetTerm N f (c, vs) x).sum =
        c * (((expJetSplit slot us).map fun vs =>
          (vs.map fun u => complexIndependentJet u f x).prod).sum) * R x := by
      calc
        _ = ((expJetSplit slot us).map fun vs =>
            c * ((vs.map fun u => complexIndependentJet u f x).prod) * R x).sum := by
              apply list_sum_congr
              intro vs hvs
              change c * ((vs.map fun u => complexIndependentJet u f x).prod) *
                  (Complex.exp (f x) - exponentialTaylor (N - vs.length) (f x)) = _
              rw [hpieceLen vs hvs]
        _ = (((expJetSplit slot us).map fun vs =>
            c * ((vs.map fun u => complexIndependentJet u f x).prod)).sum) * R x := by
              rw [← list_sum_map_mul_right]
        _ = c * (((expJetSplit slot us).map fun vs =>
            (vs.map fun u => complexIndependentJet u f x).prod).sum) * R x := by
              rw [list_sum_map_mul_left]
    have happended : expRemJetTerm N f (c, us ++ [[slot]]) x =
        c * (P x * complexIndependentJet [slot] f x) *
          (Complex.exp (f x) - exponentialTaylor (N - (us.length + 1)) (f x)) := by
      simp [expRemJetTerm, P, List.map_append, List.prod_append,
        hdecr]
    have hprodR : fderiv ℝ (P * R) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1)) =
        (((expJetSplit slot us).map fun vs =>
            (vs.map fun u => complexIndependentJet u f x).prod).sum) * R x +
          P x * ((Complex.exp (f x) - exponentialTaylor (k - 1) (f x)) *
            complexIndependentJet [slot] f x) := by
      change fderiv ℝ (fun y => P y * R y) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
      rw [hmul, hPderiv]
      change fderiv ℝ R x (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _ at hRderiv
      rw [hRderiv]
    rw [hfun]
    change fderiv ℝ (fun y => c * (P y * R y)) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
    have hconst : fderiv ℝ (fun y => c * (P y * R y)) x =
        c • fderiv ℝ (P * R) x := by
      simpa only [Pi.mul_apply] using (fderiv_const_mul (hP.mul hR) c)
    rw [hconst, smul_apply, smul_eq_mul, hprodR]
    simp only [branch, term, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, List.map_map, Function.comp_def, add_zero]
    rw [hsplit, happended]
    rw [show k = N - us.length from rfl, hdecr]
    ring
  rw [list_sum_congr (expJetForm word)
    (fun p => fderiv ℝ (term p) x (Pi.single slot.1 (if slot.2 then Complex.I else 1)))
    (fun p => ((branch p).map fun q => term q x).sum) hstep]
  rw [show expJetForm (slot :: word) = (expJetForm word).flatMap branch from rfl]
  simp only [expRemJetEval, List.map_flatMap, list_sum_flatMap]

private theorem expRemJetTerm_differentiableAt {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (N : ℕ) (p : ℂ × List (List (ComplexDerivativeSlot d)))
    {x : ComplexSpace d} (hx : x ∈ U) :
    DifferentiableAt ℝ (fun y => expRemJetTerm N f p y) x := by
  obtain ⟨c, us⟩ := p
  have hterm_eq : (fun y => expRemJetTerm N f (c, us) y) = fun y =>
      c * (((us.map fun u => complexIndependentJet u f y).prod) *
        (Complex.exp (f y) - exponentialTaylor (N - us.length) (f y))) := by
    funext y
    change c * ((us.map fun u => complexIndependentJet u f y).prod) *
        (Complex.exp (f y) - exponentialTaylor (N - us.length) (f y)) = _
    ring
  rw [hterm_eq]
  apply DifferentiableAt.const_mul
  exact (differentiableAt_list_prod_single us f x (fun u _ =>
      ((independentJet_smooth hU hf u).contDiffAt (hU.mem_nhds hx)).differentiableAt
        (by simp))).mul
      (((hf.cexp.sub (exponentialTaylor_smooth hf (N - us.length))).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp))

private theorem expRemJetEval_differentiableAt {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (N : ℕ) (terms : List (ℂ × List (List (ComplexDerivativeSlot d))))
    {x : ComplexSpace d} (hx : x ∈ U) :
    DifferentiableAt ℝ (fun y => expRemJetEval terms N f y) x := by
  induction terms with
  | nil =>
      have hz : (fun y => expRemJetEval [] N f y) = fun _ => (0 : ℂ) := by
        funext y
        simp [expRemJetEval]
      rw [hz]
      exact differentiableAt_const _
  | cons p ps ih =>
      have hcons : (fun y => expRemJetEval (p :: ps) N f y) =
          fun y => expRemJetTerm N f p y + expRemJetEval ps N f y := by
        funext y
        simp [expRemJetEval]
      rw [hcons]
      exact (expRemJetTerm_differentiableAt hU hf N p hx).add ih

/-- The exact finite Faà formula for the independent jets of the exponential
Taylor defect. -/
private theorem independentJet_exp_sub_taylor_word {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (word : List (ComplexDerivativeSlot d)) (N : ℕ)
    {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word
      (fun y => Complex.exp (f y) - exponentialTaylor N (f y)) x =
      expRemJetEval (expJetForm word) N f x := by
  induction word generalizing x with
  | nil =>
      simp [complexIndependentJet, expJetForm, expRemJetEval, expRemJetTerm]
  | cons slot word ih =>
      let defect : ComplexSpace d → ℂ :=
        fun y => Complex.exp (f y) - exponentialTaylor N (f y)
      have hdefect : ContDiffOn ℝ (⊤ : ℕ∞) defect U := by
        dsimp [defect]
        exact hf.cexp.sub (exponentialTaylor_smooth hf N)
      have hlocal : complexIndependentJet word defect =ᶠ[nhds x]
          (fun y => expRemJetEval (expJetForm word) N f y) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih hy
      have hdiffEval : DifferentiableAt ℝ
          (fun y => expRemJetEval (expJetForm word) N f y) x :=
        expRemJetEval_differentiableAt hU hf N _ hx
      change fderiv ℝ (complexIndependentJet word defect) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
      rw [hlocal.fderiv_eq]
      exact expRemJetEval_slot hU hf slot word N hx

/-! ### Uniform per-term and per-word bounds without smallness of `δ` -/

/-- A product of bounded complex numbers is bounded by a power of the bound. -/
private theorem listNormProd_le_pow (values : List ℂ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hvalues : ∀ a ∈ values, ‖a‖ ≤ δ) :
    ‖values.prod‖ ≤ δ ^ values.length := by
  induction values with
  | nil => simp
  | cons a values ih =>
    have ha : ‖a‖ ≤ δ := hvalues a (by simp)
    have htail : ∀ b ∈ values, ‖b‖ ≤ δ := by
      intro b hb
      exact hvalues b (by simp [hb])
    have hrec := ih htail
    rw [List.prod_cons, List.length_cons, norm_mul]
    calc
      ‖a‖ * ‖values.prod‖ ≤ δ * δ ^ values.length :=
        mul_le_mul ha hrec (norm_nonneg _) hδ
      _ = δ ^ (values.length + 1) := by rw [pow_succ]; ring

/-- One Faà term with a uniform cap `δcap ≥ δ` for the jets and the value:
the decay `δ ^ P` survives in both cases `us.length ≤ P` and `us.length > P`
(in the latter the truncated Taylor polynomial is zero and the extra powers
of `δ` are absorbed by the cap, since every factor word is short). -/
private theorem expRemJetTerm_bound {f : ComplexSpace d → ℂ} {x : ComplexSpace d}
    (P N : ℕ) {δ δcap : ℝ} {c : ℂ} {us : List (List (ComplexDerivativeSlot d))}
    (hδ : 0 ≤ δ) (hcap : δ ≤ δcap)
    (hz : ‖f x‖ ≤ δ)
    (hval : ∀ u ∈ us, ‖complexIndependentJet u f x‖ ≤ δ)
    (hlen : us.length ≤ N) :
    ‖expRemJetTerm P f (c, us) x‖ ≤
      ‖c‖ * δ ^ P * (Real.exp δcap * max 1 (δcap ^ N)) := by
  have hC : 0 < Real.exp δcap := Real.exp_pos _
  have hmax : max 1 (δcap ^ N) ≥ 1 := le_max_left _ _
  have hvals : ∀ a ∈ us.map (fun u => complexIndependentJet u f x), ‖a‖ ≤ δ := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    exact hval u hu
  have hprod : ‖(us.map (fun u => complexIndependentJet u f x)).prod‖ ≤ δ ^ us.length := by
    simpa [List.length_map] using listNormProd_le_pow _ δ hδ hvals
  have hzpow : ‖f x‖ ^ (P - us.length) ≤ δ ^ (P - us.length) :=
    pow_le_pow_left₀ (norm_nonneg _) hz _
  have hexpval : ‖Complex.exp (f x) - exponentialTaylor (P - us.length) (f x)‖ ≤
      δ ^ (P - us.length) * Real.exp δcap :=
    (exponentialTaylor_remainder (P - us.length) (f x)).trans
      (mul_le_mul hzpow (Real.exp_le_exp.mpr (le_trans hz hcap)) (by positivity)
        (by positivity))
  by_cases hcase : us.length ≤ P
  · have hrew : δ ^ us.length * δ ^ (P - us.length) = δ ^ P := by
      rw [← pow_add]
      congr 1
      omega
    rw [expRemJetTerm, norm_mul, norm_mul]
    calc
      ‖c‖ * ‖(us.map (fun u => complexIndependentJet u f x)).prod‖ *
          ‖Complex.exp (f x) - exponentialTaylor (P - us.length) (f x)‖
          ≤ ‖c‖ * δ ^ us.length * (δ ^ (P - us.length) * Real.exp δcap) :=
            mul_le_mul (mul_le_mul le_rfl hprod (norm_nonneg _) (norm_nonneg c))
              hexpval (by positivity) (by positivity)
      _ = ‖c‖ * (δ ^ us.length * δ ^ (P - us.length)) * Real.exp δcap := by ring
      _ = ‖c‖ * δ ^ P * Real.exp δcap := by rw [hrew]
      _ ≤ ‖c‖ * δ ^ P * (Real.exp δcap * max 1 (δcap ^ N)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hstep : Real.exp δcap ≤ Real.exp δcap * max 1 (δcap ^ N) := by
              have h2 : Real.exp δcap * 1 ≤ Real.exp δcap * max 1 (δcap ^ N) :=
                mul_le_mul_of_nonneg_left (le_max_left 1 (δcap ^ N)) (Real.exp_nonneg _)
              simpa using h2
            exact hstep
  · push_neg at hcase
    have hP0 : P - us.length = 0 := by omega
    have hTaylor0 : exponentialTaylor (P - us.length) (f x) = 0 := by
      rw [hP0]
      simp [exponentialTaylor]
    have hnormexp : ‖Complex.exp (f x)‖ ≤ Real.exp δcap :=
      (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (le_trans hz hcap))
    have hcapmono : δ ^ (us.length - P) ≤ max 1 (δcap ^ N) := by
      refine le_trans (pow_le_pow_left₀ hδ hcap _) ?_
      by_cases h3 : 1 ≤ δcap
      · exact le_trans (pow_le_pow_right₀ h3 (by omega)) (le_max_right _ _)
      · push_neg at h3
        exact le_trans (pow_le_one₀ (hδ.trans hcap) h3.le) (le_max_left _ _)
    have hsplit : δ ^ us.length = δ ^ P * δ ^ (us.length - P) := by
      rw [← pow_add]
      congr 1
      omega
    rw [expRemJetTerm, hTaylor0, sub_zero, norm_mul, norm_mul]
    calc
      ‖c‖ * ‖(us.map (fun u => complexIndependentJet u f x)).prod‖ * ‖Complex.exp (f x)‖
          ≤ ‖c‖ * δ ^ us.length * Real.exp δcap :=
            mul_le_mul (mul_le_mul le_rfl hprod (norm_nonneg _) (norm_nonneg c))
              hnormexp (by positivity) (by positivity)
      _ = ‖c‖ * (δ ^ P * δ ^ (us.length - P)) * Real.exp δcap := by
            rw [hsplit]
      _ ≤ ‖c‖ * (δ ^ P * max 1 (δcap ^ N)) * Real.exp δcap := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcapmono
                (pow_nonneg hδ _)) (norm_nonneg c)) (Real.exp_nonneg _)
      _ = ‖c‖ * δ ^ P * (Real.exp δcap * max 1 (δcap ^ N)) := by ring

/-- The whole Faà evaluation at a word of length at most `N`: each term has
coefficient one and factor words that are sublists of the queried word, so the
per-term bound applies with the jet bound on short words. -/
private theorem expRemJetEval_bound {f : ComplexSpace d → ℂ} {x : ComplexSpace d}
    {P N : ℕ} {δ δcap : ℝ} (hδ : 0 ≤ δ) (hcap : δ ≤ δcap)
    (hz : ‖f x‖ ≤ δ) (hjet : JetBound f x N δ)
    (word : List (ComplexDerivativeSlot d)) (hword : word.length ≤ N) :
    ‖expRemJetEval (expJetForm word) P f x‖ ≤
      N.factorial * δ ^ P * (Real.exp δcap * max 1 (δcap ^ N)) := by
  have hterm : ∀ p ∈ expJetForm word,
      ‖expRemJetTerm P f p x‖ ≤
        ‖(1 : ℂ)‖ * δ ^ P * (Real.exp δcap * max 1 (δcap ^ N)) := by
    intro p hp
    obtain ⟨h1, hlen⟩ := expJetForm_shape word p hp
    have hsub := expJetForm_mem_sublist word p hp
    refine le_trans
      (expRemJetTerm_bound P N hδ hcap hz ?_ (hlen.trans hword)) ?_
    · intro u hu
      exact hjet u ((hsub u hu).length_le.trans hword)
    · refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by rw [h1]) (pow_nonneg hδ _)) (by positivity)
  refine (norm_listSum_le (expJetForm word) (fun p => expRemJetTerm P f p x)
    (‖(1 : ℂ)‖ * δ ^ P * (Real.exp δcap * max 1 (δcap ^ N))) hterm).trans ?_
  have hlen : ((expJetForm word).length : ℝ) ≤ N.factorial := by
    exact_mod_cast le_trans (expJetForm_length_le_factorial word) (Nat.factorial_le hword)
  have hpos : 0 ≤ δ ^ P * (Real.exp δcap * max 1 (δcap ^ N)) := by
    positivity
  calc
    ((expJetForm word).length : ℝ) * (‖(1 : ℂ)‖ * δ ^ P * (Real.exp δcap * max 1 (δcap ^ N)))
        ≤ N.factorial * (‖(1 : ℂ)‖ * δ ^ P * (Real.exp δcap * max 1 (δcap ^ N))) :=
      mul_le_mul_of_nonneg_right hlen (by positivity)
    _ = N.factorial * δ ^ P * (Real.exp δcap * max 1 (δcap ^ N)) := by
        rw [norm_one]; ring

/-- Independent jets of the exponential Taylor defect, without any smallness
restriction: the decay `δ ^ P` is coupled to a uniform cap `δcap` for the jets
and the point value. -/
private theorem jetBound_exp_sub_taylor_general {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (P N : ℕ) {x : ComplexSpace d} (hx : x ∈ U)
    {δ δcap : ℝ} (hδ : 0 ≤ δ) (hcap : δ ≤ δcap) (hz : ‖f x‖ ≤ δ)
    (hjet : JetBound f x N δ) :
    JetBound (fun y => Complex.exp (f y) - exponentialTaylor P (f y)) x N
      ((N.factorial : ℝ) * δ ^ P * (Real.exp δcap * max 1 (δcap ^ N))) := by
  intro w hw
  rw [independentJet_exp_sub_taylor_word hU hf w P hx]
  exact expRemJetEval_bound hδ hcap hz hjet w hw

end TaylorRemainder

section TaylorZero

/-- The zero series approximates a family whose jets decay with the stated
rate at every cutoff. -/
private theorem bandApprox_zero_of_jets {F0 : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {N : ℕ} {η c : ℝ}
    (hsmooth : ∀ a sign z, z ∈ bandFringe A E a sign i →
      ∃ U : Set (ComplexSpace (n + k)), IsOpen U ∧ (A.test a).input z ∈ U ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (F0 a sign z) U)
    (hjets : ∀ c₀ ≤ c, ∃ (K : ℝ) (H : RateThreshold m), FamilyThreshold A H ∧
      ∀ a sign z, z ∈ bandFringe A E a sign i →
        H.Ready (A.test a).path z.re →
        JetBound (F0 a sign z) ((A.test a).input z) N
          (K * Real.exp (-(c₀ - η) * (((A.test a).geometry.determination sign i).scale i z).re))) :
    BandApprox A E F0 (TailSeries.zero C D i hi) N η c := by
  refine ⟨hsmooth, ?_, ?_, ?_⟩
  · intro c' hc' _
    exact absurd hc' (Set.notMem_empty c')
  · intro c' hc' _
    exact absurd hc' (Set.notMem_empty c')
  · intro c₀ hc₀
    obtain ⟨K, H, hFam, hJ⟩ := hjets c₀ hc₀
    refine ⟨K, H, hFam, ?_⟩
    have hT0 : (TailSeries.zero C D i hi).terms c₀ = ∅ := by
      unfold TailSeries.zero TailSeries.terms
      simp
    intro a sign z hz hr ρ r
    refine JetBound.of_eq ?_ (hJ a sign z hz hr)
    funext y
    have hzero := terms_sum_zero_of_empty (TailSeries.zero C D i hi) hT0
      (fun c' : {x // x ∈ (TailSeries.zero C D i hi).terms c₀} =>
        bandWeight ρ c'.1 y *
          (((TailSeries.zero C D i hi).coef c'.1).fn sign).value (r c'.1 c'.2).representative y)
    simp [hzero]

/-- The exponential Taylor remainder of order `P` against the zero series,
with loss `P * η`. The jets of `g` decay like `exp(-(min c δ_s - η) Y)` (its
`approx` at the cutoff `min c δ_s`, below which `s` has no terms), so the
Taylor defect decays like `exp(-P (min c δ_s - η) Y) ≤ exp(-(c₀ - P η) Y)`
because `P min c δ_s > c`. No smallness of `g` is needed: the powers of the
jet bound beyond `P` are absorbed by the uniform cap `K₀`. -/
private theorem taylorRemainder_zeroApprox
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} (hs : s.Positive) {N : ℕ} {η c : ℝ}
    (h : BandApprox A E g s N η c) (hη : 0 ≤ η) (hηc : η < c)
    (hηs : η < (s.exists_lower hs).choose) (P : ℕ)
    (hPc : c < P * min c (s.exists_lower hs).choose) :
    BandApprox A E
      (fun a sign z y => Complex.exp (g a sign z y) - exponentialTaylor P (g a sign z y))
      (TailSeries.zero C D i hi) N (P * η) c := by
  have hc : 0 < c := lt_of_le_of_lt hη hηc
  have hδs : 0 < (s.exists_lower hs).choose := (s.exists_lower hs).choose_spec.1
  have hcs : min c (s.exists_lower hs).choose ≤ c := min_le_left _ _
  have hcst : 0 < min c (s.exists_lower hs).choose := lt_min hc hδs
  have hηcs : η < min c (s.exists_lower hs).choose := lt_min hηc hηs
  have hterms : s.terms (min c (s.exists_lower hs).choose) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro a ha
    obtain ⟨hsup, hlt⟩ := (TailSeries.mem_terms s (min c (s.exists_lower hs).choose) a).mp ha
    have hge := (s.exists_lower hs).choose_spec.2 a hsup
    exact absurd hlt (by linarith [min_le_right c (s.exists_lower hs).choose])
  refine bandApprox_zero_of_jets ?_ ?_
  · intro a sign z hz
    obtain ⟨U, hU, hxU, hg⟩ := h.smooth a sign z hz
    exact ⟨U, hU, hxU, (hg.cexp).sub (exponentialTaylor_smooth hg P)⟩
  · intro c₀ hc₀
    set K₀ := approxConst h (min c (s.exists_lower hs).choose) hcs with hK₀def
    set C₀ := Real.exp K₀ * max 1 (K₀ ^ N) with hC₀def
    have hC₀nn : 0 ≤ C₀ := by
      dsimp [C₀]; positivity
    refine ⟨((N.factorial : ℝ) * C₀ * K₀ ^ P),
      approxThreshold h (min c (s.exists_lower hs).choose) hcs,
      approxThreshold_family h (min c (s.exists_lower hs).choose) hcs, ?_⟩
    intro mem sign z hz hr
    set x := (A.test mem).input z with hxdef
    set Y := (((A.test mem).geometry.determination sign i).scale i z).re with hYdef
    have hY : 0 ≤ Y := (fringe_scale_re_pos hz).le
    obtain ⟨U, hU, hxU, hg⟩ := h.smooth mem sign z hz
    obtain ⟨room, hxroom, htag, _, _⟩ := exists_band_room (E mem) sign i
      (BandRoom.belowSide_subset_domain _ (BandRoom.fringe_subset_belowSide _ hz.1))
    set ρ : RepresentativeAt (C.logarithm sign i i) ((E mem).lift sign i) x :=
      ⟨room.logarithm i, ((room.mem_domain x).mp hxroom).1 i, (room.logarithm_lift i).trans htag⟩
      with hρdef
    have hjetg : JetBound (g mem sign z) x N
        (K₀ * Real.exp (-(min c (s.exists_lower hs).choose - η) * Y)) :=
      approx_jet_of_terms_empty h hcs hterms hz hr ρ
    have hK₀nn : 0 ≤ K₀ := const_nonneg_of_jet (Real.exp_pos _) hjetg
    have hδle : K₀ * Real.exp (-(min c (s.exists_lower hs).choose - η) * Y) ≤ K₀ := by
      have h1 : K₀ * Real.exp (-(min c (s.exists_lower hs).choose - η) * Y) ≤ K₀ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hK₀nn
        rw [show (1:ℝ) = Real.exp 0 from Real.exp_zero.symm]
        refine Real.exp_le_exp.mpr ?_
        have hpos : 0 ≤ (min c (s.exists_lower hs).choose - η) * Y :=
          mul_nonneg (by linarith) hY
        linarith
      simpa using h1
    have hval : ‖g mem sign z x‖ ≤
        K₀ * Real.exp (-(min c (s.exists_lower hs).choose - η) * Y) :=
      hjetg [] (Nat.zero_le _)
    have hT := jetBound_exp_sub_taylor_general (f := g mem sign z) hU hg P N hxU
      (hδ := mul_nonneg hK₀nn (Real.exp_nonneg _)) (hcap := hδle)
      (hz := hval) (hjet := hjetg)
    have hrate : c₀ - P * η ≤ P * (min c (s.exists_lower hs).choose - η) := by
      have h1 : c < P * min c (s.exists_lower hs).choose := hPc
      nlinarith
    have hδpow : (K₀ * Real.exp (-(min c (s.exists_lower hs).choose - η) * Y)) ^ P ≤
        K₀ ^ P * Real.exp (-(c₀ - P * η) * Y) := by
      rw [mul_pow, ← Real.exp_nat_mul (-(min c (s.exists_lower hs).choose - η) * Y) P]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hK₀nn _)
      refine Real.exp_le_exp.mpr ?_
      have h1 : (c₀ - P * η) * Y ≤ P * (min c (s.exists_lower hs).choose - η) * Y :=
        mul_le_mul_of_nonneg_right hrate hY
      have h2 : P * (-(min c (s.exists_lower hs).choose - η) * Y) =
          -(P * (min c (s.exists_lower hs).choose - η) * Y) := by ring
      have h3 : -(c₀ - P * η) * Y = -((c₀ - P * η) * Y) := by ring
      rw [h2, h3]
      exact neg_le_neg h1
    refine hT.mono ?_
    calc
      (N.factorial : ℝ) *
          (K₀ * Real.exp (-(min c (s.exists_lower hs).choose - η) * Y)) ^ P * C₀
          ≤ (N.factorial : ℝ) * (K₀ ^ P * Real.exp (-(c₀ - P * η) * Y)) * C₀ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hδpow
      _ = ((N.factorial : ℝ) * C₀ * K₀ ^ P) * Real.exp (-(c₀ - P * η) * Y) := by ring

end TaylorZero

section Powers

/-! ### The zero family against the zero series -/

private theorem complexIndependentJet_zero {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (x : ComplexSpace d) :
    complexIndependentJet w (fun _ : ComplexSpace d => (0 : ℂ)) x = 0 := by
  induction w generalizing x with
  | nil => rfl
  | cons slot rest ih =>
    have hfun : complexIndependentJet rest (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0 := by
      funext y
      exact ih y
    simp [complexIndependentJet, hfun]

/-- The zero function is approximated by the zero series at any loss. -/
private theorem bandApprox_zero {N : ℕ} {η c : ℝ} :
    BandApprox A E (fun _ _ _ _ => (0 : ℂ)) (TailSeries.zero C D i hi) N η c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _
    exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, contDiffOn_const⟩
  · intro c' hc' _
    exact absurd hc' (Set.notMem_empty c')
  · intro c' hc' _
    exact absurd hc' (Set.notMem_empty c')
  · intro c₀ _
    refine ⟨0, emptyThreshold, emptyThreshold_family, ?_⟩
    intro a sign z _ _ ρ r
    have hjet0 : JetBound (fun _ : ComplexSpace (n + k) => (0 : ℂ))
        ((A.test a).input z) N (0 * Real.exp (-(c₀ - η) *
          (((A.test a).geometry.determination sign i).scale i z).re)) := by
      intro w _
      rw [complexIndependentJet_zero w _, zero_mul]
      exact le_of_eq norm_zero
    have hT0 : (TailSeries.zero C D i hi).terms c₀ = ∅ := by
      unfold TailSeries.zero TailSeries.terms
      simp
    have hfun : (fun y => (0 : ℂ) - ∑ c' ∈ ((TailSeries.zero C D i hi).terms c₀).attach,
        bandWeight ρ c'.1 y *
          (((TailSeries.zero C D i hi).coef c'.1).fn sign).value
            (r c'.1 c'.2).representative y) =
        (fun _ : ComplexSpace (n + k) => (0 : ℂ)) := by
      funext y
      have hzero := terms_sum_zero_of_empty (TailSeries.zero C D i hi) hT0
        (fun c' : {x // x ∈ (TailSeries.zero C D i hi).terms c₀} =>
          bandWeight ρ c'.1 y *
            (((TailSeries.zero C D i hi).coef c'.1).fn sign).value
              (r c'.1 c'.2).representative y)
      rw [hzero]
      simp
    exact JetBound.of_eq hfun.symm hjet0

/-! ### Representatives and germs of coefficient sums -/

/-- Pointwise evaluation of a finite list sum of functions. -/
private theorem listSum_apply {X : Type} (l : List (X → ℂ)) (y : X) :
    (l.sum) y = (l.map (fun f => f y)).sum := by
  induction l with
  | nil => rfl
  | cons f rest ih =>
    rw [List.sum_cons, List.map_cons, Pi.add_apply, List.sum_cons]
    exact congrArg (f y + ·) ih

/-- A representative of a sum of coefficient tails with prescribed value: the
fold of the summand representatives. -/
private theorem exists_sumCoef_value {p : Fin m} {π : Space p.val}
    (xs : List (CoefTail C D p π)) (sign : Bool) {t : Tag} {x : ComplexSpace (n + k)}
    (v : CoefTail C D p π → ComplexSpace (n + k) → ℂ)
    (hv : ∀ z ∈ xs, ∃ r : RepresentativeAt (z.fn sign) t x,
      (z.fn sign).value r.representative = v z) :
    ∃ r : RepresentativeAt ((CoefTail.sum xs).fn sign) t x,
      ∀ y, ((CoefTail.sum xs).fn sign).value r.representative y = (xs.map v).sum y := by
  induction xs with
  | nil =>
    obtain ⟨r0⟩ := rep_liftedConstant 0 t x
    obtain ⟨s, hs⟩ := repOf_fn_eq
      (show (liftedConstant Tag (n + k) 0) =
          (CoefTail.sum ([] : List (CoefTail C D p π))).fn sign from by
        rw [coefTail_sum_fn, List.map_nil, List.foldr_nil]) r0
    refine ⟨s, fun y => ?_⟩
    rw [hs]
    trans (0 : ℂ)
    · rfl
    · rw [listSum_apply]
      simp
  | cons z zs ih =>
    obtain ⟨rz, hvz⟩ := hv z (List.mem_cons_self ..)
    obtain ⟨rt, hvt⟩ := ih (fun w hw => hv w (by simp [hw]))
    let ra := addRepAt rz rt
    have hra : ∀ y, (liftedAdd (z.fn sign) ((CoefTail.sum zs).fn sign)).value
        ra.representative y = v z y + (zs.map v).sum y := by
      intro y
      rw [addRepAt_value, congrFun hvz y, hvt y]
    obtain ⟨s, hs⟩ := repOf_fn_eq
      (show (liftedAdd (z.fn sign) ((CoefTail.sum zs).fn sign)) =
          (CoefTail.sum (z :: zs)).fn sign from by
        rw [coefTail_sum_fn (z :: zs) sign, coefTail_sum_fn zs sign, List.map_cons,
          List.foldr_cons]) ra
    refine ⟨s, fun y => ?_⟩
    rw [congrFun hs y, hra y, listSum_apply (zs.map v) y,
      listSum_apply ((z :: zs).map v) y, List.map_cons, List.map_cons, List.sum_cons]

/-- The value of any representative of a zero-tail coefficient vanishes. -/
private theorem zeroCoef_value {p : Fin m} {π : Space p.val} (sign : Bool) {t : Tag}
    {x : ComplexSpace (n + k)}
    (r : RepresentativeAt ((CoefTail.zero C D p π).fn sign) t x) :
    ((CoefTail.zero C D p π).fn sign).value r.representative = fun _ => (0 : ℂ) := by
  funext y
  rfl

/-- A finite list sum vanishes when every summand does. -/
private theorem listSum_eq_zero_of_zero {M : Type} [AddCommMonoid M] (l : List M)
    (h : ∀ z ∈ l, z = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons z rest ih =>
    rw [List.sum_cons, h z (List.mem_cons_self ..),
      ih (fun w hw => h w (List.mem_cons_of_mem _ hw)), add_zero]

/-- Beyond a prefix of `k` summands that are zero tails, the full sum and the
prefix sum have mutually matching germs. -/
private theorem sumCoef_germ_prefix {p : Fin m} {π : Space p.val}
    (l : List (CoefTail C D p π)) (KK : ℕ) (hk : KK ≤ l.length)
    (sign : Bool) (t : Tag) (x : ComplexSpace (n + k))
    (v : CoefTail C D p π → ComplexSpace (n + k) → ℂ)
    (hv : ∀ z ∈ l, ∃ r : RepresentativeAt (z.fn sign) t x,
      (z.fn sign).value r.representative = v z)
    (hzero : ∀ z ∈ l.drop KK, ∀ r : RepresentativeAt (z.fn sign) t x,
      (z.fn sign).value r.representative = fun _ => (0 : ℂ)) :
    ∃ rE : RepresentativeAt ((CoefTail.sum (l.take KK)).fn sign) t x,
      (∀ r : RepresentativeAt ((CoefTail.sum l).fn sign) t x,
        ((CoefTail.sum l).fn sign).value r.representative =ᶠ[nhds x]
          ((CoefTail.sum (l.take KK)).fn sign).value rE.representative) ∧
      (∀ r' : RepresentativeAt ((CoefTail.sum (l.take KK)).fn sign) t x,
        ∃ rF : RepresentativeAt ((CoefTail.sum l).fn sign) t x,
          ((CoefTail.sum l).fn sign).value rF.representative =ᶠ[nhds x]
            ((CoefTail.sum (l.take KK)).fn sign).value r'.representative) := by
  classical
  obtain ⟨rFull, hFull⟩ := exists_sumCoef_value l sign v hv
  have hvk : ∀ z ∈ l.take KK, ∃ r : RepresentativeAt (z.fn sign) t x,
      (z.fn sign).value r.representative = v z := fun z hz => hv z (List.take_subset KK l hz)
  obtain ⟨rTake, hTake⟩ := exists_sumCoef_value (l.take KK) sign v hvk
  have hmap : (l.map v) = ((l.take KK).map v) ++ ((l.drop KK).map v) := by
    conv_lhs => rw [← List.take_append_drop KK l]
    rw [List.map_append]
  have hzero_sum : ((l.drop KK).map v).sum = 0 := by
    refine listSum_eq_zero_of_zero _ ?_
    intro z0 hz0
    obtain ⟨z0m, hz0m, rfl⟩ := List.mem_map.mp hz0
    obtain ⟨rz0, hvz0⟩ := hv z0m (List.drop_subset _ _ hz0m)
    funext w
    rw [← hvz0]
    exact congrFun (hzero z0m hz0m rz0) w
  have hsum : (l.map v).sum = ((l.take KK).map v).sum := by
    rw [hmap, List.sum_append, hzero_sum, add_zero]
  have hFullFn : ((CoefTail.sum l).fn sign).value rFull.representative = (l.map v).sum :=
    funext hFull
  have hTakeFn : ((CoefTail.sum (l.take KK)).fn sign).value rTake.representative =
      ((l.take KK).map v).sum := funext hTake
  refine ⟨rTake, ?_, ?_⟩
  · intro r
    exact (representative_value_eventuallyEq _ r rFull).trans
      (((Filter.EventuallyEq.of_eq hFullFn).trans (Filter.EventuallyEq.of_eq hsum)).trans
        (Filter.EventuallyEq.of_eq hTakeFn).symm)
  · intro r'
    refine ⟨rFull, ?_⟩
    exact (((representative_value_eventuallyEq _ r' rTake).trans
      ((Filter.EventuallyEq.of_eq hTakeFn).trans (Filter.EventuallyEq.of_eq hsum.symm))).trans
      (Filter.EventuallyEq.of_eq hFullFn.symm)).symm

end Powers

section FiniteSum

/-! ### Representatives of power coefficients -/

private theorem pair_mem_of_list {x y : TailSeries C D i hi} {a : ℝ} {q : ℝ × ℝ}
    (hq : q ∈ (TailSeries.pairs_finite x y a).toFinset.toList) :
    q.1 ∈ x.support ∧ q.2 ∈ y.support ∧ q.1 + q.2 = a := by
  have hfin : q ∈ (TailSeries.pairs_finite x y a).toFinset :=
    Finset.mem_toList.mp hq
  have hset : q ∈ TailSeries.pairs x y a :=
    (Set.Finite.mem_toFinset (TailSeries.pairs_finite x y a)).mp hfin
  simpa [TailSeries.pairs] using hset

/-- A representative of a finite sum of coefficient tails exists when every
summand has one. -/
private theorem sumCoef_rep {p : Fin m} {π : Space p.val} (xs : List (CoefTail C D p π))
    (sign : Bool) (t : Tag) (x : ComplexSpace (n + k))
    (h : ∀ z ∈ xs, Nonempty (RepresentativeAt (z.fn sign) t x)) :
    Nonempty (RepresentativeAt ((CoefTail.sum xs).fn sign) t x) := by
  induction xs with
  | nil =>
    obtain ⟨r0⟩ := rep_liftedConstant 0 t x
    obtain ⟨s0, _⟩ := repOf_fn_eq
      (show (liftedConstant Tag (n + k) 0) =
          (CoefTail.sum ([] : List (CoefTail C D p π))).fn sign from by
        rw [coefTail_sum_fn, List.map_nil, List.foldr_nil]) r0
    exact ⟨s0⟩
  | cons z zs ih =>
    obtain ⟨rz⟩ := h z (List.mem_cons_self ..)
    obtain ⟨rt⟩ := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    obtain ⟨s0, _⟩ := repOf_fn_eq
      (show (liftedAdd (z.fn sign) ((CoefTail.sum zs).fn sign)) =
          (CoefTail.sum (z :: zs)).fn sign from by
        rw [coefTail_sum_fn (z :: zs) sign, coefTail_sum_fn zs sign, List.map_cons,
          List.foldr_cons])
      (addRepAt rz rt)
    exact ⟨s0⟩

/-- The coefficient function of a product of series is the fold of the
lifted products over the pair list. -/
private theorem mulCoef_fn (x y : TailSeries C D i hi)
    (control : x.ProductControl y) (a : ℝ) (sign : Bool) :
    ((x.mul y control).coef a).fn sign =
      ((TailSeries.pairs_finite x y a).toFinset.toList.attach.map fun q =>
        liftedMul ((x.coef q.1.1).fn sign) ((y.coef q.1.2).fn sign)).foldr liftedAdd
          (liftedConstant Tag (n + k) 0) := by
  have hcoef : (x.mul y control).coef a = CoefTail.sum
      ((TailSeries.pairs_finite x y a).toFinset.toList.attach.map fun q =>
        ((x.coef q.1.1).mul (y.coef q.1.2)
          (childPrefix_nonneg i (x.nonneg _ (pair_mem_of_list q.2).1))
          (childPrefix_nonneg i (y.nonneg _ (pair_mem_of_list q.2).2.1))
          (control _ (pair_mem_of_list q.2).1 _ (pair_mem_of_list q.2).2.1)).cast
          (by rw [childPrefix_add, (pair_mem_of_list q.2).2.2])) := rfl
  rw [hcoef, coefTail_sum_fn]
  refine congrArg (List.foldr liftedAdd (liftedConstant Tag (n + k) 0)) ?_
  rw [List.map_map]
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply, CoefTail.cast_fn, coefTail_mul_fn]

/-- Representatives exist for every coefficient of every power of `s` below
the maximal cutoff. -/
private theorem powCoef_rep {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η c : ℝ} (h : BandApprox A E g s N η c)
    (pay : ∀ n, s.PowerControl n) : ∀ (n : ℕ) (a : ℝ), a < c → ∀ (mem : ι) (sign : Bool) (z : ℂ),
      z ∈ bandFringe A E mem sign i →
      Nonempty (RepresentativeAt (((TailSeries.pow s n (pay n)).coef a).fn sign)
        ((E mem).lift sign ⟨i.val + 1, hi⟩) ((A.test mem).input z)) := by
  intro n
  induction n with
  | zero =>
    intro a ha mem sign z hz
    by_cases h0 : a = 0
    · have hfn : ((TailSeries.pow s 0 (pay 0)).coef a).fn sign = liftedConstant Tag (n + k) 1 := by
        have hbeta : (TailSeries.pow s 0 (pay 0)).coef a =
            (if h : a = 0 then (CoefTail.const C D ⟨i.val + 1, hi⟩ 0 1).cast
                (by rw [h, childPrefix_zero])
              else CoefTail.zero C D ⟨i.val + 1, hi⟩ (childPrefix i a)) := rfl
        rw [hbeta, dif_pos h0, CoefTail.cast_fn, coefTail_const_fn]
      obtain ⟨r⟩ := rep_liftedConstant 1 ((E mem).lift sign ⟨i.val + 1, hi⟩)
        ((A.test mem).input z)
      obtain ⟨s0, _⟩ := repOf_fn_eq hfn.symm r
      exact ⟨s0⟩
    · have hfn : ((TailSeries.pow s 0 (pay 0)).coef a).fn sign = liftedConstant Tag (n + k) 0 := by
        have hbeta : (TailSeries.pow s 0 (pay 0)).coef a =
            (if h : a = 0 then (CoefTail.const C D ⟨i.val + 1, hi⟩ 0 1).cast
                (by rw [h, childPrefix_zero])
              else CoefTail.zero C D ⟨i.val + 1, hi⟩ (childPrefix i a)) := rfl
        rw [hbeta, dif_neg h0, coefTail_zero_fn]
      obtain ⟨r⟩ := rep_liftedConstant 0 ((E mem).lift sign ⟨i.val + 1, hi⟩)
        ((A.test mem).input z)
      obtain ⟨s0, _⟩ := repOf_fn_eq hfn.symm r
      exact ⟨s0⟩
  | succ n ih =>
    intro a ha mem sign z hz
    have hok : ∀ q ∈ (TailSeries.pairs_finite (TailSeries.pow s n (pay n)) s a).toFinset.toList.attach,
        Nonempty (RepresentativeAt
          (liftedMul (((TailSeries.pow s n (pay n)).coef q.1.1).fn sign) ((s.coef q.1.2).fn sign))
          ((E mem).lift sign ⟨i.val + 1, hi⟩) ((A.test mem).input z)) := by
      intro q hq
      have hp := pair_mem_of_list q.2
      have hnn1 : 0 ≤ q.1.1 := (TailSeries.pow s n (pay n)).nonneg q.1.1 hp.1
      have hnn2 : 0 ≤ q.1.2 := s.nonneg q.1.2 hp.2.1
      have hq1le : q.1.1 ≤ a := by linarith
      have hq2le : q.1.2 ≤ a := by linarith
      obtain ⟨r1⟩ := ih q.1.1 (by linarith) mem sign z hz
      obtain ⟨r2⟩ := h.reps q.1.2 hp.2.1 (by linarith) mem sign z hz
      exact ⟨mulRepAt r1 r2⟩
    let ps : List (CoefTail C D ⟨i.val + 1, hi⟩ (childPrefix i a)) :=
      (TailSeries.pairs_finite (TailSeries.pow s n (pay n)) s a).toFinset.toList.attach.map fun q =>
        (((TailSeries.pow s n (pay n)).coef q.1.1).mul (s.coef q.1.2)
          (childPrefix_nonneg i ((TailSeries.pow s n (pay n)).nonneg q.1.1
            (pair_mem_of_list q.2).1))
          (childPrefix_nonneg i (s.nonneg q.1.2 (pair_mem_of_list q.2).2.1))
          ((show (s.pow n (pay n)).ProductControl s from (pay (n+1)).2 (pay n))
            q.1.1 (pair_mem_of_list q.2).1 q.1.2 (pair_mem_of_list q.2).2.1)).cast
          (by rw [childPrefix_add, (pair_mem_of_list q.2).2.2])
    have hps : ∀ z0 ∈ ps, Nonempty (RepresentativeAt (z0.fn sign)
        ((E mem).lift sign ⟨i.val + 1, hi⟩) ((A.test mem).input z)) := by
      intro z0 hz0
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz0
      obtain ⟨r0⟩ := hok q hq
      have hfn : (liftedMul (((TailSeries.pow s n (pay n)).coef q.1.1).fn sign)
            ((s.coef q.1.2).fn sign)) =
          ((((TailSeries.pow s n (pay n)).coef q.1.1).mul (s.coef q.1.2)
              (childPrefix_nonneg i ((TailSeries.pow s n (pay n)).nonneg q.1.1
                (pair_mem_of_list q.2).1))
              (childPrefix_nonneg i (s.nonneg q.1.2 (pair_mem_of_list q.2).2.1))
              ((show (s.pow n (pay n)).ProductControl s from (pay (n+1)).2 (pay n))
                q.1.1 (pair_mem_of_list q.2).1 q.1.2 (pair_mem_of_list q.2).2.1)).cast
            (by rw [childPrefix_add, (pair_mem_of_list q.2).2.2])).fn sign := by
        rw [CoefTail.cast_fn, coefTail_mul_fn]
      exact nonempty_repOf_fn_eq hfn ⟨r0⟩
    obtain ⟨r⟩ := sumCoef_rep ps sign ((E mem).lift sign ⟨i.val + 1, hi⟩)
      ((A.test mem).input z) hps
    obtain ⟨s0, _⟩ := repOf_fn_eq
      (show (CoefTail.sum ps).fn sign =
          ((TailSeries.pow s (n + 1) (pay (n + 1))).coef a).fn sign from by
        have hpsfn : (ps.map fun z0 => z0.fn sign) =
            ((TailSeries.pairs_finite (TailSeries.pow s n (pay n)) s a).toFinset.toList.attach.map
              fun q => liftedMul (((TailSeries.pow s n (pay n)).coef q.1.1).fn sign)
                ((s.coef q.1.2).fn sign)) := by
          show (((TailSeries.pairs_finite (TailSeries.pow s n (pay n)) s a).toFinset.toList.attach.map
              fun q => (((TailSeries.pow s n (pay n)).coef q.1.1).mul (s.coef q.1.2)
                (childPrefix_nonneg i ((TailSeries.pow s n (pay n)).nonneg q.1.1
                  (pair_mem_of_list q.2).1))
                (childPrefix_nonneg i (s.nonneg q.1.2 (pair_mem_of_list q.2).2.1))
                ((show (s.pow n (pay n)).ProductControl s from (pay (n+1)).2 (pay n))
                  q.1.1 (pair_mem_of_list q.2).1 q.1.2 (pair_mem_of_list q.2).2.1)).cast
                (by rw [childPrefix_add, (pair_mem_of_list q.2).2.2])).map
            (fun z0 => z0.fn sign)) = _
          rw [List.map_map]
          refine List.map_congr_left fun q _ => ?_
          simp only [Function.comp_apply, CoefTail.cast_fn, coefTail_mul_fn]
        have hpow : TailSeries.pow s (n + 1) (pay (n + 1)) = TailSeries.mul (TailSeries.pow s n (pay n)) s ((pay (n+1)).2 (pay n)) := rfl
        rw [hpow, mulCoef_fn (TailSeries.pow s n (pay n)) s ((pay (n+1)).2 (pay n)) a sign, coefTail_sum_fn ps sign, hpsfn])
      r
    exact ⟨s0⟩

end FiniteSum

section Assembly

/-! ### Completeness in representatives of the auxiliary series -/

/-- Coefficients of the zero series outside its (empty) support have
representatives. -/
private theorem repComplete_zero : (TailSeries.zero C D i hi).RepComplete := by
  intro a ha sign t x0
  have hfn : ((TailSeries.zero C D i hi).coef a).fn sign = liftedConstant Tag (n + k) 0 := by
    rw [show (TailSeries.zero C D i hi).coef a = CoefTail.zero C D ⟨i.val + 1, hi⟩
        (childPrefix i a) from rfl, coefTail_zero_fn]
  obtain ⟨r⟩ := rep_liftedConstant 0 t x0
  exact ⟨(repOf_fn_eq hfn.symm r).choose⟩

/-- Coefficients of a scaled series outside the support have representatives. -/
private theorem repComplete_scale (κ : ℂ) (x : TailSeries C D i hi) :
    (x.scale κ).RepComplete := by
  intro a ha sign t x0
  have hcoef : (x.scale κ).coef a = CoefTail.zero C D ⟨i.val + 1, hi⟩ (childPrefix i a) := by
    simp only [TailSeries.scale]
    rw [dif_neg (show a ∉ x.support from ha)]
  rw [hcoef, coefTail_zero_fn]
  exact rep_liftedConstant 0 t x0

/-- Coefficients of a sum outside the support have representatives. -/
private theorem repComplete_add {x y : TailSeries C D i hi} (hx : x.RepComplete)
    (hy : y.RepComplete) : (x.add y).RepComplete := by
  intro a ha sign t x0
  have hsup : a ∉ x.support ∧ a ∉ y.support := by
    refine ⟨fun hmem => ha (Set.mem_union_left _ hmem), fun hmem => ha (Set.mem_union_right _ hmem)⟩
  obtain ⟨rx⟩ := hx a hsup.1 sign t x0
  obtain ⟨ry⟩ := hy a hsup.2 sign t x0
  exact rep_liftedAdd rx ry

/-- Coefficients of a finite list sum outside the support have representatives. -/
private theorem repComplete_listSum (xs : List (TailSeries C D i hi))
    (h : ∀ x ∈ xs, x.RepComplete) : (TailSeries.listSum C D i hi xs).RepComplete := by
  induction xs with
  | nil => exact repComplete_zero
  | cons x xs ih =>
    refine repComplete_add ?_ (ih fun w hw => h w (List.mem_cons_of_mem _ hw))
    exact h x (List.mem_cons_self ..)

/-- The map over the attach of an empty list is empty. -/
private theorem attach_map_eq_nil.{u,v} {α : Type u} {β : Type v} {l : List α}
    (f : {x // x ∈ l} → β) (hl : l = []) : l.attach.map f = [] := by
  subst hl
  rfl

/-- Coefficients of powers of `s` outside their supports have representatives. -/
private theorem repComplete_pow {s : TailSeries C D i hi} (pay : ∀ n, s.PowerControl n) (n : ℕ) :
    (TailSeries.pow s n (pay n)).RepComplete := by
  cases n with
  | zero =>
    intro a ha sign t x0
    have h0 : ¬(a = 0) := fun h0 => ha (Set.mem_singleton_iff.mpr h0)
    have hcoef : (TailSeries.pow s 0 (pay 0)).coef a = CoefTail.zero C D ⟨i.val + 1, hi⟩
        (childPrefix i a) := by
      have hbeta : (TailSeries.pow s 0 (pay 0)).coef a =
          (if h : a = 0 then (CoefTail.const C D ⟨i.val + 1, hi⟩ 0 1).cast
              (by rw [h, childPrefix_zero])
            else CoefTail.zero C D ⟨i.val + 1, hi⟩ (childPrefix i a)) := rfl
      rw [hbeta, dif_neg h0]
    rw [hcoef, coefTail_zero_fn]
    exact rep_liftedConstant 0 t x0
  | succ j =>
    intro a ha sign t x0
    have hfn : (((TailSeries.pow s (j + 1) (pay (j + 1))).coef a).fn sign) =
        liftedConstant Tag (n + k) 0 := by
      show (CoefTail.sum
        ((TailSeries.pairs_finite (TailSeries.pow s j (pay j)) s a).toFinset.toList.attach.map
          fun q => (((TailSeries.pow s j (pay j)).coef q.1.1).mul (s.coef q.1.2)
            (childPrefix_nonneg i ((TailSeries.pow s j (pay j)).nonneg q.1.1
              (pair_mem_of_list q.2).1))
            (childPrefix_nonneg i (s.nonneg q.1.2 (pair_mem_of_list q.2).2.1))
            ((show (s.pow j (pay j)).ProductControl s from (pay (j+1)).2 (pay j))
              q.1.1 (pair_mem_of_list q.2).1 q.1.2 (pair_mem_of_list q.2).2.1)).cast
            (by rw [childPrefix_add, (pair_mem_of_list q.2).2.2]))).fn sign =
        liftedConstant Tag (n + k) 0
      have hnil : ((TailSeries.pairs_finite (TailSeries.pow s j (pay j)) s a).toFinset.toList) = [] := by
        refine Finset.toList_eq_nil.mpr ?_
        refine Finset.eq_empty_iff_forall_notMem.mpr ?_
        intro q hq
        have hp := pair_mem_of_list (Finset.mem_toList.mpr hq)
        exact ha (Set.mem_image2.mpr ⟨q.1, hp.1, q.2, hp.2.1, hp.2.2⟩)
      have hmapnil : ((TailSeries.pairs_finite (TailSeries.pow s j (pay j)) s a).toFinset.toList.attach.map
          fun q => (((TailSeries.pow s j (pay j)).coef q.1.1).mul (s.coef q.1.2)
            (childPrefix_nonneg i ((TailSeries.pow s j (pay j)).nonneg q.1.1
              (pair_mem_of_list q.2).1))
            (childPrefix_nonneg i (s.nonneg q.1.2 (pair_mem_of_list q.2).2.1))
            ((show (s.pow j (pay j)).ProductControl s from (pay (j+1)).2 (pay j))
              q.1.1 (pair_mem_of_list q.2).1 q.1.2 (pair_mem_of_list q.2).2.1)).cast
            (by rw [childPrefix_add, (pair_mem_of_list q.2).2.2])) = [] :=
        attach_map_eq_nil (β := CoefTail C D ⟨i.val + 1, hi⟩ (childPrefix i a)) _ hnil
      rw [hmapnil, coefTail_sum_fn, List.map_nil, List.foldr_nil]
    obtain ⟨r⟩ := rep_liftedConstant 0 t x0
    exact ⟨(repOf_fn_eq hfn.symm r).choose⟩

/-! ### The finite sum of scaled powers as one approximation -/

/-- The fold of series adds is complete in representatives. -/
private theorem repComplete_foldAdd (S : ℕ → TailSeries C D i hi)
    (hrc : ∀ m, (S m).RepComplete) :
    ∀ ns : List ℕ, (ns.foldr (fun (m : ℕ) (acc : TailSeries C D i hi) => (S m).add acc)
      (TailSeries.zero C D i hi)).RepComplete := by
  intro ns
  induction ns with
  | nil => exact repComplete_zero
  | cons m ns ih => exact repComplete_add (hrc m) ih

/-- Folding band approximations over a list of indices adds the functions and
the series in the same order. -/
private theorem bandApprox_foldAdd {N : ℕ} {c : ℝ} (lossF : ℕ → ℝ)
    (F : ℕ → ι → Bool → ℂ → ComplexSpace (n + k) → ℂ)
    (S : ℕ → TailSeries C D i hi)
    (hF : ∀ m, BandApprox A E (F m) (S m) N (lossF m) c)
    (hrc : ∀ m, (S m).RepComplete) :
    ∀ ns : List ℕ,
      BandApprox A E
        (fun a sign z y => (ns.map fun m => F m a sign z y).foldr (· + ·) 0)
        (ns.foldr (fun (m : ℕ) (acc : TailSeries C D i hi) => (S m).add acc)
          (TailSeries.zero C D i hi)) N (List.foldr max 0 (List.map lossF ns)) c := by
  intro ns
  induction ns with
  | nil =>
    have hz0 : BandApprox A E (fun _ _ _ _ => (0 : ℂ)) (TailSeries.zero C D i hi) N 0 c :=
      bandApprox_zero (N := N) (η := 0) (c := c)
    refine BandApprox.mono' hz0 (le_refl N) (le_of_eq (show (0:ℝ) = (([] : List ℕ).map lossF).foldr max 0 from rfl)) (le_refl c)
  | cons m ns ih =>
    have hfun : (fun a sign z y => ((m :: ns).map fun j => F j a sign z y).foldr (· + ·) 0) =
        (fun a sign z y => F m a sign z y +
          ((ns.map fun j => F j a sign z y).foldr (· + ·) 0)) := by
      funext a sign z y
      simp [List.map_cons, List.foldr_cons]
    have hser : ((m :: ns).foldr (fun (j : ℕ) (acc : TailSeries C D i hi) => (S j).add acc)
        (TailSeries.zero C D i hi)) =
        (S m).add (ns.foldr (fun (j : ℕ) (acc : TailSeries C D i hi) => (S j).add acc)
          (TailSeries.zero C D i hi)) := rfl
    have hLle : List.foldr max 0 (List.map lossF ns) ≤
        max (lossF m) (List.foldr max 0 (List.map lossF ns)) := le_max_right _ _
    have hmle : lossF m ≤ max (lossF m) (List.foldr max 0 (List.map lossF ns)) :=
      le_max_left _ _
    rw [hfun, hser]
    refine BandApprox.mono'
      (BandApprox.add (BandApprox.mono' (hF m) (le_refl N) hmle (le_refl c))
        (BandApprox.mono' ih (le_refl N) hLle (le_refl c)) (hrc m)
        (repComplete_foldAdd S hrc ns)) (le_refl N) (le_of_eq rfl) (le_refl c)

/-- A finite sum equals the fold of the mapped list. -/
private theorem list_foldr_add_init {M : Type} [AddCommMonoid M] (xs : List M) (z : M) :
    xs.foldr (· + ·) z = xs.foldr (· + ·) 0 + z := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldr_cons, List.foldr_cons, ih, add_assoc]

/-- The finite sum over a range equals the fold of the mapped list. -/
private theorem sum_range_eq_foldr (F : ℕ → ℂ) : ∀ P : ℕ,
    ∑ n ∈ Finset.range P, F n = ((List.range P).map F).foldr (· + ·) 0 := by
  intro P
  induction P with
  | zero => simp
  | succ P ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.foldr_append,
      List.map_cons, List.foldr_cons, List.map_nil, List.foldr_nil,
      list_foldr_add_init, ih, add_zero]

/-- A series agrees with itself below any cutoff. -/
private theorem coefAgree_refl (x : TailSeries C D i hi) (c : ℝ) : x.CoefAgree x c := by
  refine ⟨fun a _ => Iff.rfl, ?_⟩
  intro a _ _ sign t x0
  exact ⟨fun r => ⟨r, Filter.EventuallyEq.rfl⟩, fun r => ⟨r, Filter.EventuallyEq.rfl⟩⟩

end Assembly

section Powers2

/-! ### Band approximations of the powers of `g` -/

/-- All jets of order at least one of a constant function vanish. -/
private theorem complexIndependentJet_const_one_eq_zero {d : ℕ} :
    ∀ (rest : List (ComplexDerivativeSlot d)) (slot : ComplexDerivativeSlot d)
      (x : ComplexSpace d),
      complexIndependentJet (slot :: rest) (fun _ : ComplexSpace d => (1 : ℂ)) x = (0 : ℂ) := by
  intro rest
  induction rest with
  | nil =>
    intro slot x
    show fderiv ℝ (fun _ => (1 : ℂ)) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = (0 : ℂ)
    simp
  | cons s2 r2 ih2 =>
    intro slot x
    show fderiv ℝ (complexIndependentJet (s2 :: r2) (fun _ : ComplexSpace d => (1 : ℂ))) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = (0 : ℂ)
    rw [(funext (ih2 s2) : complexIndependentJet (s2 :: r2)
        (fun _ : ComplexSpace d => (1 : ℂ)) = fun _ => (0 : ℂ))]
    simp

/-- The foldr max of a list is bounded when the default and every element is. -/
private theorem foldr_max_le {l : List ℝ} {B : ℝ} (h0 : 0 ≤ B)
    (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => exact h0
  | cons x rest ih =>
    show max x (rest.foldr max 0) ≤ B
    exact max_le (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The constant function `1` against the constant series, at loss zero. -/
private theorem bandApprox_one {N : ℕ} {c : ℝ} :
    BandApprox A E (fun _ _ _ _ => (1 : ℂ)) (TailSeries.constant C D i hi 1) N 0 c := by
  have hcoef0 : ∀ sign : Bool, ((TailSeries.constant C D i hi 1).coef 0).fn sign =
      liftedConstant Tag (n + k) 1 := by
    intro sign
    have hbeta : (TailSeries.constant C D i hi 1).coef 0 =
        (CoefTail.const C D ⟨i.val + 1, hi⟩ 0 1).cast (by rw [childPrefix_zero]) := by
      show (TailSeries.later (CoefTail.const C D ⟨i.val + 1, hi⟩ 0 1)).coef 0 = _
      have hb : (TailSeries.later (CoefTail.const C D ⟨i.val + 1, hi⟩ 0 1)).coef 0 =
          (if h : (0 : ℝ) = 0 then (CoefTail.const C D ⟨i.val + 1, hi⟩ 0 1).cast
              (by rw [h, childPrefix_zero])
            else CoefTail.zero C D ⟨i.val + 1, hi⟩ (childPrefix i 0)) := rfl
      rw [hb, dif_pos rfl]
    rw [hbeta, CoefTail.cast_fn, coefTail_const_fn]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a sign z hz
    exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, contDiffOn_const⟩
  · intro c' hc' hlt a sign z hz
    by_cases h0 : c' = 0
    · subst h0
      obtain ⟨r0⟩ := rep_liftedConstant 1 ((E a).lift sign ⟨i.val + 1, hi⟩)
        ((A.test a).input z)
      exact ⟨(repOf_fn_eq (hcoef0 sign).symm r0).choose⟩
    · have hfn : ((TailSeries.constant C D i hi 1).coef c').fn sign =
          liftedConstant Tag (n + k) 0 := by
        have hbeta : (TailSeries.constant C D i hi 1).coef c' =
            (if h : c' = 0 then (CoefTail.const C D ⟨i.val + 1, hi⟩ 0 1).cast
                (by rw [h, childPrefix_zero])
              else CoefTail.zero C D ⟨i.val + 1, hi⟩ (childPrefix i c')) := rfl
        rw [hbeta, dif_neg h0, coefTail_zero_fn]
      obtain ⟨r0⟩ := rep_liftedConstant 0 ((E a).lift sign ⟨i.val + 1, hi⟩)
        ((A.test a).input z)
      exact ⟨(repOf_fn_eq hfn.symm r0).choose⟩
  · intro c' hc' hlt
    refine ⟨1, emptyThreshold, emptyThreshold_family, ?_⟩
    intro a sign z hz hr r
    by_cases h0 : c' = 0
    · subst h0
      obtain ⟨r1⟩ := rep_liftedConstant 1 ((E a).lift sign ⟨i.val + 1, hi⟩)
        ((A.test a).input z)
      obtain ⟨s1, hs1⟩ := repOf_fn_eq (hcoef0 sign).symm r1
      have hval : (((TailSeries.constant C D i hi 1).coef 0).fn sign).value r.representative =ᶠ[nhds
          ((A.test a).input z)] (fun _ => (1 : ℂ)) :=
        (representative_value_eventuallyEq _ r s1).trans
          ((Filter.EventuallyEq.of_eq hs1).trans
            (Filter.EventuallyEq.of_eq (by funext w; rfl)))
      refine (JetBound.of_eventuallyEq hval.symm
        (jetBound_const 1 ((A.test a).input z) N)).mono ?_
      simp
    · obtain ⟨r0⟩ := rep_liftedConstant 0 ((E a).lift sign ⟨i.val + 1, hi⟩)
        ((A.test a).input z)
      have hfn0 : ((TailSeries.constant C D i hi 1).coef c').fn sign =
          liftedConstant Tag (n + k) 0 := by
        have hbeta : (TailSeries.constant C D i hi 1).coef c' =
            (if h : c' = 0 then (CoefTail.const C D ⟨i.val + 1, hi⟩ 0 1).cast
                (by rw [h, childPrefix_zero])
              else CoefTail.zero C D ⟨i.val + 1, hi⟩ (childPrefix i c')) := rfl
        rw [hbeta, dif_neg h0, coefTail_zero_fn]
      obtain ⟨s0, hs0⟩ := repOf_fn_eq hfn0.symm r0
      have hval : (((TailSeries.constant C D i hi 1).coef c').fn sign).value r.representative =ᶠ[nhds
          ((A.test a).input z)] (fun _ => (0 : ℂ)) :=
        (representative_value_eventuallyEq _ r s0).trans
          ((Filter.EventuallyEq.of_eq hs0).trans
            (Filter.EventuallyEq.of_eq (by funext w; rfl)))
      refine (JetBound.of_eventuallyEq hval.symm
        (jetBound_const 0 ((A.test a).input z) N)).mono ?_
      simp
  · intro c₀ hc₀
    by_cases hc₀pos : 0 < c₀
    · refine ⟨0, emptyThreshold, emptyThreshold_family, ?_⟩
      intro a sign z hz hr ρ r
      have hmem : (0 : ℝ) ∈ (TailSeries.constant C D i hi 1).terms c₀ :=
        (TailSeries.mem_terms _ _ _).mpr ⟨Set.mem_singleton _, hc₀pos⟩
      have hsum (t : ComplexSpace (n + k)) :
          (∑ c' ∈ ((TailSeries.constant C D i hi 1).terms c₀).attach,
            bandWeight ρ c'.1 t *
              (((TailSeries.constant C D i hi 1).coef c'.1).fn sign).value
                (r c'.1 c'.2).representative t) =
            bandWeight ρ 0 t *
              (((TailSeries.constant C D i hi 1).coef 0).fn sign).value
                (r 0 hmem).representative t := by
        rw [Finset.sum_eq_single_of_mem (a := ⟨(0 : ℝ), hmem⟩) (h := Finset.mem_attach _ _)]
        intro b _hb hne_b
        exfalso
        exact hne_b (Subtype.ext (Set.mem_singleton_iff.mp
          ((TailSeries.mem_terms (TailSeries.constant C D i hi 1) c₀ b.1).mp b.2).1))
      have hval : (((TailSeries.constant C D i hi 1).coef 0).fn sign).value
          (r 0 hmem).representative = fun _ => (1 : ℂ) := by
        obtain ⟨r1⟩ := rep_liftedConstant 1 ((E a).lift sign ⟨i.val + 1, hi⟩)
          ((A.test a).input z)
        obtain ⟨s1, hs1⟩ := repOf_fn_eq (hcoef0 sign) (r 0 hmem)
        funext t
        rw [← congrFun hs1 t]
        rfl
      have hfun : (fun y => (1 : ℂ) -
            ∑ c' ∈ ((TailSeries.constant C D i hi 1).terms c₀).attach,
              bandWeight ρ c'.1 y *
                (((TailSeries.constant C D i hi 1).coef c'.1).fn sign).value
                  (r c'.1 c'.2).representative y) =
          (fun _ : ComplexSpace (n + k) => (0 : ℂ)) := by
        funext y
        rw [hsum y, hval]
        simp [bandWeight]
      have hjet0 : JetBound (fun _ : ComplexSpace (n + k) => (0 : ℂ))
          ((A.test a).input z) N (0 * Real.exp (-(c₀ - 0) *
            (((A.test a).geometry.determination sign i).scale i z).re)) := by
        intro w _
        rw [complexIndependentJet_zero w _, zero_mul]
        exact le_of_eq norm_zero
      intro w hw
      have hjet : complexIndependentJet w (fun y => (1 : ℂ) -
            ∑ c' ∈ ((TailSeries.constant C D i hi 1).terms c₀).attach,
              bandWeight ρ c'.1 y *
                (((TailSeries.constant C D i hi 1).coef c'.1).fn sign).value
                  (r c'.1 c'.2).representative y) ((A.test a).input z) =
          complexIndependentJet w (fun _ : ComplexSpace (n + k) => (0 : ℂ))
            ((A.test a).input z) :=
        (Hilbert16.Blueprint.complexIndependentJet_eventuallyEq
          (Filter.EventuallyEq.of_eq hfun) w).self_of_nhds
      rw [hjet, complexIndependentJet_zero w _, zero_mul]
      exact le_of_eq norm_zero
    · push_neg at hc₀pos
      refine ⟨1, emptyThreshold, emptyThreshold_family, ?_⟩
      intro a sign z hz hr ρ r w _
      have hY : 0 ≤ (((A.test a).geometry.determination sign i).scale i z).re :=
        (fringe_scale_re_pos hz).le
      have hT : (TailSeries.constant C D i hi 1).terms c₀ = (∅ : Finset ℝ) :=
        terms_eq_empty_of_nonpos _ hc₀pos
      have hfun : (fun y => (1 : ℂ) -
            ∑ c' ∈ ((TailSeries.constant C D i hi 1).terms c₀).attach,
              bandWeight ρ c'.1 y *
                (((TailSeries.constant C D i hi 1).coef c'.1).fn sign).value
                  (r c'.1 c'.2).representative y) =
          (fun _ : ComplexSpace (n + k) => (1 : ℂ)) := by
        funext y
        have hsum := terms_sum_zero_of_empty (TailSeries.constant C D i hi 1) hT
          (fun c' : {x // x ∈ (TailSeries.constant C D i hi 1).terms c₀} =>
            bandWeight ρ c'.1 y *
              (((TailSeries.constant C D i hi 1).coef c'.1).fn sign).value
                (r c'.1 c'.2).representative y)
        rw [hsum]
        simp
      have hjet : complexIndependentJet w (fun y => (1 : ℂ) -
            ∑ c' ∈ ((TailSeries.constant C D i hi 1).terms c₀).attach,
              bandWeight ρ c'.1 y *
                (((TailSeries.constant C D i hi 1).coef c'.1).fn sign).value
                  (r c'.1 c'.2).representative y) ((A.test a).input z) =
          complexIndependentJet w (fun _ : ComplexSpace (n + k) => (1 : ℂ))
            ((A.test a).input z) :=
        (Hilbert16.Blueprint.complexIndependentJet_eventuallyEq
          (Filter.EventuallyEq.of_eq hfun) w).self_of_nhds
      have hjet1 : ∀ w : List (ComplexDerivativeSlot (n + k)),
          ‖complexIndependentJet w (fun _ : ComplexSpace (n + k) => (1 : ℂ))
            ((A.test a).input z)‖ ≤ (1 : ℝ) := by
        intro w
        match w with
        | [] => simp [complexIndependentJet]
        | slot :: rest =>
          have hzero := complexIndependentJet_const_one_eq_zero rest slot
            ((A.test a).input z)
          rw [hzero]
          simp
      have hexp : (1 : ℝ) ≤ Real.exp (-(c₀ - 0) *
          (((A.test a).geometry.determination sign i).scale i z).re) := by
        have h1 : 0 ≤ (-c₀) * (((A.test a).geometry.determination sign i).scale i z).re :=
          mul_nonneg (by linarith) hY
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by simpa using h1)
      have h2 : (1:ℝ) ≤ 1 * Real.exp (-(c₀ - 0) *
          (((A.test a).geometry.determination sign i).scale i z).re) := by
        rw [one_mul]
        have h3 : (0:ℝ) ≤ -(c₀ - 0) *
            (((A.test a).geometry.determination sign i).scale i z).re :=
          mul_nonneg (by linarith) hY
        have h4 : (1:ℝ) ≤ Real.exp (-(c₀ - 0) *
            (((A.test a).geometry.determination sign i).scale i z).re) := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr h3
        linarith
      rw [hjet]
      exact le_trans (hjet1 w) h2

/-- The powers of `g` are band-approximated by the powers of `s`, with the
summed losses and an extra loss `δ₀` per product. -/
private theorem pow_bandApprox {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η δ₀ c : ℝ}
    (pay : ∀ n, s.PowerControl n)
    (h : BandApprox A E g s N η c) (B : DifferentiatedPacketBounds A E)
    (hNW : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ W.derivatives)
    (hη : 0 ≤ η) (hδ₀ : 0 < δ₀) (hc : 0 ≤ c) :
    ∀ j : ℕ, 1 ≤ j →
      BandApprox A E (fun a sign z y => (g a sign z y) ^ j) (TailSeries.pow s j (pay j))
        N (j * η + j * δ₀) c := by
  intro j h1
  induction j with
  | zero => exact absurd h1 (by norm_num)
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      -- j + 1 = 1: the product of the constant one and `g`
      have hbase0 : BandApprox A E (fun a sign z y => (g a sign z y) ^ 0)
          (TailSeries.pow s 0 (pay 0)) N 0 c := by
        refine BandApprox.congr bandApprox_one ?_ (coefAgree_refl _ c)
        intro a sign z hz
        refine Filter.EventuallyEq.of_eq ?_
        funext y
        simp
      have hstep := BandApprox.mul hbase0 h B hNW (by positivity) hη hδ₀ hc ((pay 1).2 (pay 0))
      refine BandApprox.mono' (BandApprox.congr hstep ?_ (coefAgree_refl _ c)) (le_refl N)
        (le_of_eq ?_) (le_refl c)
      · intro a sign z hz
        refine Filter.EventuallyEq.of_eq ?_
        funext y
        simp
      · push_cast
        ring
    · have hnn1 : 0 ≤ (j : ℝ) := le_trans (by norm_num) (Nat.cast_le.mpr hj1)
      have hp1 : 0 ≤ (j : ℝ) * η := mul_nonneg hnn1 hη
      have hp2 : 0 ≤ (j : ℝ) * δ₀ := mul_nonneg hnn1 hδ₀.le
      have hnn : 0 ≤ (j : ℝ) * η + (j : ℝ) * δ₀ := by linarith
      have hstep := BandApprox.mul (ih hj1) h B hNW hnn hη hδ₀ hc ((pay (j+1)).2 (pay j))
      refine BandApprox.mono' (BandApprox.congr hstep ?_ (coefAgree_refl _ c)) (le_refl N)
        (le_of_eq ?_) (le_refl c)
      · intro a sign z hz
        refine Filter.EventuallyEq.of_eq ?_
        funext y
        show (g a sign z y) ^ ((j : ℕ) + 1) =
          (g a sign z y) ^ (j : ℕ) * g a sign z y
        rw [pow_succ]
      · push_cast
        ring

end Powers2

section FinSum2

variable {W : PacketRequest m n k b} {ι : Type}
variable {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}

/-- The per-piece loss of the scaled power `m`. -/
private def pieceLoss (η δ₀ : ℝ) (m : ℕ) : ℝ := (m:ℝ) * η + (m:ℝ) * δ₀

/-- The scaled powers are complete in representatives. -/
private theorem repComplete_scaled_pow (s : TailSeries C D i hi) (pay : ∀ n, s.PowerControl n) (n : ℕ) :
    ((TailSeries.pow s n (pay n)).scale ((n.factorial : ℂ)⁻¹)).RepComplete :=
  repComplete_scale _ _

/-- The finite list sum of the scaled powers of `s` up to `P`. -/
private def sumSeries (s : TailSeries C D i hi) (pay : ∀ n, s.PowerControl n) (P : ℕ) : TailSeries C D i hi :=
  List.foldr (fun (m : ℕ) (acc : TailSeries C D i hi) =>
      ((TailSeries.pow s m (pay m)).scale ((m.factorial : ℂ)⁻¹)).add acc)
    (TailSeries.zero C D i hi) (List.range P)

/-- The finite sum of the scaled powers approximates the finite sum of the
powers of `g`, with each piece's loss raised to the common maximum. -/
private theorem sumSeries_bandApprox {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η δ₀ c : ℝ}
    (pay : ∀ n, s.PowerControl n)
    (h : BandApprox A E g s N η c) (B : DifferentiatedPacketBounds A E)
    (hNW : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ W.derivatives)
    (hη : 0 ≤ η) (hδ₀ : 0 < δ₀) (hc : 0 ≤ c) (P : ℕ) :
    BandApprox A E
      (fun a sign z y =>
        List.foldr (fun x1 x2 => x1 + x2) 0
          (List.map (fun m => (m.factorial : ℂ)⁻¹ * (g a sign z y) ^ m) (List.range P)))
      (sumSeries s pay P)
      N (List.foldr max 0 (List.map (pieceLoss η δ₀) (List.range P))) c := by
  have key : ∀ m : ℕ,
      BandApprox A E
        (fun a sign z y => ((m.factorial : ℂ)⁻¹ * (g a sign z y) ^ m))
        ((TailSeries.pow s m (pay m)).scale ((m.factorial : ℂ)⁻¹)) N ((m:ℝ) * η + (m:ℝ) * δ₀) c := by
    intro m
    by_cases hm : m = 0
    · subst hm
      refine BandApprox.scale
        (BandApprox.mono' (BandApprox.congr (h := bandApprox_one (N := N) (c := c))
          (fun a sign z hz => Filter.EventuallyEq.of_eq (by funext y; rfl))
          (coefAgree_refl _ c)) (le_refl N) (le_of_eq (by push_cast; ring)) (le_refl c))
        ((Nat.factorial 0 : ℂ)⁻¹)
    · have h1m : 1 ≤ m := by omega
      exact BandApprox.scale
        (pow_bandApprox pay h B hNW hη hδ₀ hc m h1m) ((m.factorial : ℂ)⁻¹)
  show BandApprox A E
    (fun a sign z y =>
      List.foldr (fun x1 x2 => x1 + x2) 0
        (List.map (fun m => (m.factorial : ℂ)⁻¹ * (g a sign z y) ^ m) (List.range P)))
    (List.foldr (fun (m : ℕ) (acc : TailSeries C D i hi) =>
        ((TailSeries.pow s m (pay m)).scale ((m.factorial : ℂ)⁻¹)).add acc)
      (TailSeries.zero C D i hi) (List.range P))
    N (List.foldr max 0 (List.map (pieceLoss η δ₀) (List.range P))) c
  exact bandApprox_foldAdd (pieceLoss η δ₀)
    (fun m a sign z y => ((m.factorial : ℂ)⁻¹ * (g a sign z y) ^ m))
    (fun m => (TailSeries.pow s m (pay m)).scale ((m.factorial : ℂ)⁻¹)) key
    (fun m => repComplete_scaled_pow s pay m) (List.range P)

end FinSum2

section PrefixAgree

/-! ### Agreement of the finite sum with the exponential series below the cutoff -/

/-- The `m`-th scaled power of a series. -/
private def expPiece (s : TailSeries C D i hi) (pay : ∀ n, s.PowerControl n) (m : ℕ) : TailSeries C D i hi :=
  (TailSeries.pow s m (pay m)).scale ((m.factorial : ℂ)⁻¹)

/-- The coefficient of a fold of sums is the sum of the coefficients. -/
private theorem foldr_add_coef (S : ℕ → TailSeries C D i hi) (ns : List ℕ) (a : ℝ) :
    (ns.foldr (fun (m : ℕ) (acc : TailSeries C D i hi) => (S m).add acc)
      (TailSeries.zero C D i hi)).coef a =
    CoefTail.sum (ns.map fun m => (S m).coef a) := by
  induction ns with
  | nil => rfl
  | cons m ns ih =>
    show ((S m).coef a).add ((ns.foldr (fun (j : ℕ) (acc : TailSeries C D i hi) => (S j).add acc)
        (TailSeries.zero C D i hi)).coef a) =
      CoefTail.sum ((m :: ns).map fun j => (S j).coef a)
    rw [show CoefTail.sum ((m :: ns).map fun j => (S j).coef a) =
        ((S m).coef a).add (CoefTail.sum (ns.map fun j => (S j).coef a)) from rfl, ih]

/-- The support of a fold of sums is the union of the summands' supports. -/
private theorem foldr_add_support (S : ℕ → TailSeries C D i hi) (ns : List ℕ) (a : ℝ) :
    a ∈ (ns.foldr (fun (m : ℕ) (acc : TailSeries C D i hi) => (S m).add acc)
      (TailSeries.zero C D i hi)).support ↔ ∃ m ∈ ns, a ∈ (S m).support := by
  induction ns with
  | nil =>
    show a ∈ (TailSeries.zero C D i hi).support ↔ ∃ m ∈ ([] : List ℕ), a ∈ (S m).support
    simp [TailSeries.zero]
  | cons m ns ih =>
    show a ∈ (S m).support ∨ a ∈ (List.foldr (fun (j : ℕ) (acc : TailSeries C D i hi) =>
        (S j).add acc) (TailSeries.zero C D i hi) ns).support ↔
      ∃ j ∈ (m :: ns), a ∈ (S j).support
    rw [ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨j, hj, hmem⟩)
      · exact ⟨m, Or.inl rfl, h⟩
      · exact ⟨j, Or.inr hj, hmem⟩
    · rintro ⟨j, hjm | hj, hmem⟩
      · rw [hjm] at hmem
        exact Or.inl hmem
      · exact Or.inr ⟨j, hj, hmem⟩

/-- The coefficient of the finite sum of scaled powers is the finite sum of the
coefficients of the pieces. -/
private theorem sumSeries_coef (s : TailSeries C D i hi) (pay : ∀ n, s.PowerControl n) (P : ℕ) (a : ℝ) :
    (sumSeries s pay P).coef a =
      CoefTail.sum ((List.range P).map fun m => (expPiece s pay m).coef a) :=
  foldr_add_coef (fun m => expPiece s pay m) (List.range P) a

/-- The support of the finite sum of scaled powers is the union of the supports
of the powers below `P`. -/
private theorem sumSeries_support (s : TailSeries C D i hi) (pay : ∀ n, s.PowerControl n) (P : ℕ) (a : ℝ) :
    a ∈ (sumSeries s pay P).support ↔ ∃ m, m < P ∧ a ∈ (TailSeries.pow s m (pay m)).support := by
  have h := foldr_add_support (fun m => expPiece s pay m) (List.range P) a
  refine ⟨?_, ?_⟩
  · intro ha
    obtain ⟨m, hm, hmem⟩ := h.mp ha
    exact ⟨m, List.mem_range.mp hm, hmem⟩
  · rintro ⟨m, hm, hmem⟩
    exact h.mpr ⟨m, List.mem_range.mpr hm, hmem⟩

/-- The support of the exponential series is the union of the supports of all
powers. -/
private theorem exp_support (s : TailSeries C D i hi) (pay : ∀ n, s.PowerControl n) (hs : s.Positive) (a : ℝ) :
    a ∈ (s.exp hs pay).support ↔ ∃ n, a ∈ (TailSeries.pow s n (pay n)).support :=
  Set.mem_iUnion

/-- Adding the zero series on the left does not change the support. -/
private theorem zero_add_support (x : TailSeries C D i hi) :
    ((TailSeries.zero C D i hi).add x).support = x.support :=
  Set.empty_union x.support

/-! ### Representatives of folds of sums -/

/-- A right fold of sums of lifted functions ending in the zero function. -/
private def lsumList {d : ℕ} (gs : List (LiftedFunction Tag d)) : LiftedFunction Tag d :=
  gs.foldr liftedAdd (liftedConstant Tag d 0)

/-- The first summand of a representative of a sum. -/
private def liftAddFst {d : ℕ} {F G : LiftedFunction Tag d} {lift : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt (liftedAdd F G) lift x) : RepresentativeAt F lift x :=
  ⟨r.representative.repF, r.contains.1, r.representative.coherentF.trans r.same_lift⟩

/-- The second summand of a representative of a sum. -/
private def liftAddSnd {d : ℕ} {F G : LiftedFunction Tag d} {lift : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt (liftedAdd F G) lift x) : RepresentativeAt G lift x :=
  ⟨r.representative.repG, r.contains.2, r.representative.coherentG.trans r.same_lift⟩

/-- A representative of a fold of everywhere-zero functions has value zero. -/
private theorem lsumList_zero_value {d : ℕ} {gs : List (LiftedFunction Tag d)}
    (hz : ∀ g ∈ gs, g = liftedConstant Tag d 0) {lift : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt (lsumList gs) lift x) :
    (lsumList gs).value r.representative = fun _ => 0 := by
  induction gs with
  | nil =>
    funext y
    rfl
  | cons g gs ih =>
    funext y
    have hg : g = liftedConstant Tag d 0 := hz g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g' = liftedConstant Tag d 0 :=
      fun g' hg' => hz g' (List.mem_cons_of_mem g hg')
    have h2 : (lsumList gs).value (liftAddSnd r).representative y = 0 :=
      congrFun (ih hgs (liftAddSnd r)) y
    subst hg
    show (liftedConstant Tag d 0).value (liftAddFst r).representative y +
      (lsumList gs).value (liftAddSnd r).representative y = 0
    rw [h2, add_zero]
    rfl

/-- A representative of a fold of sums restricts to the prefix when the
remaining summands vanish. -/
private theorem lsumList_take {d : ℕ} (l₁ l₂ : List (LiftedFunction Tag d))
    (hz : ∀ g ∈ l₂, g = liftedConstant Tag d 0) {lift : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt (lsumList (l₁ ++ l₂)) lift x) :
    ∃ r₁ : RepresentativeAt (lsumList l₁) lift x,
      (lsumList l₁).value r₁.representative =
        (lsumList (l₁ ++ l₂)).value r.representative := by
  induction l₁ with
  | nil =>
    refine ⟨⟨lift, trivial, rfl⟩, ?_⟩
    funext y
    show (0 : ℂ) = (lsumList l₂).value r.representative y
    rw [congrFun (lsumList_zero_value hz r) y]
  | cons g l₁ ih =>
    obtain ⟨r₁, hval⟩ := ih (liftAddSnd r)
    refine ⟨addRepAt (liftAddFst r) r₁, ?_⟩
    funext y
    show g.value (liftAddFst r).representative y + (lsumList l₁).value r₁.representative y =
      g.value (liftAddFst r).representative y +
        (lsumList (l₁ ++ l₂)).value (liftAddSnd r).representative y
    rw [hval]
    rfl

/-- A representative of a fold of sums extends past a vanishing summand with the
same value. -/
private theorem lsumList_snoc {d : ℕ} (l : List (LiftedFunction Tag d)) {z : LiftedFunction Tag d}
    (hz : z = liftedConstant Tag d 0) {lift : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt (lsumList l) lift x) :
    ∃ r' : RepresentativeAt (lsumList (l ++ [z])) lift x,
      (lsumList (l ++ [z])).value r'.representative =
        (lsumList l).value r.representative := by
  induction l with
  | nil =>
    subst hz
    refine ⟨addRepAt (F := liftedConstant Tag d 0) (G := liftedConstant Tag d 0)
      ⟨lift, trivial, rfl⟩ ⟨lift, trivial, rfl⟩, ?_⟩
    funext y
    simp [liftedConstant, lsumList, liftedAdd, List.nil_append]
  | cons g l ih =>
    obtain ⟨r', hval⟩ := ih (liftAddSnd r)
    refine ⟨addRepAt (liftAddFst r) r', ?_⟩
    funext y
    show g.value (liftAddFst r).representative y + (lsumList (l ++ [z])).value r'.representative y =
      g.value (liftAddFst r).representative y + (lsumList l).value (liftAddSnd r).representative y
    rw [hval]
    rfl

/-- A representative of a fold of sums extends along a list of vanishing
summands with the same value. -/
private theorem lsumList_extend {d : ℕ} :
    ∀ (l₂ : List (LiftedFunction Tag d)), (∀ g ∈ l₂, g = liftedConstant Tag d 0) →
      ∀ (l₁ : List (LiftedFunction Tag d)) {lift : Tag} {x : ComplexSpace d}
        (r₁ : RepresentativeAt (lsumList l₁) lift x),
        ∃ r : RepresentativeAt (lsumList (l₁ ++ l₂)) lift x,
          (lsumList (l₁ ++ l₂)).value r.representative =
            (lsumList l₁).value r₁.representative := by
  intro l₂
  induction l₂ with
  | nil =>
    intro hz l₁ lift x r₁
    rw [List.append_nil]
    exact ⟨r₁, rfl⟩
  | cons z l₂ ih =>
    intro hz l₁ lift x r₁
    have hsplit : l₁ ++ (z :: l₂) = (l₁ ++ [z]) ++ l₂ := by
      rw [List.append_assoc]
      rfl
    rw [hsplit]
    obtain ⟨r₁', hval⟩ := lsumList_snoc l₁ (hz z (List.mem_cons_self ..)) r₁
    obtain ⟨r, hval2⟩ :=
      ih (fun g hg => hz g (List.mem_cons_of_mem z hg)) (l₁ ++ [z]) r₁'
    exact ⟨r, by rw [hval2, hval]⟩

/-! ### Vanishing tails of coefficient sums -/

/-- A coefficient sum agrees with its prefix sum, in both directions, when the
remaining summands are zero tails. -/
private theorem sumCoef_take_zero {p : Fin m} {π : Space p.val}
    (l₁ l₂ : List (CoefTail C D p π))
    (hz : ∀ z ∈ l₂, ∀ sign, z.fn sign = liftedConstant Tag (n + k) 0)
    (sign : Bool) (lift : Tag) (x0 : ComplexSpace (n + k)) :
    (∀ r : RepresentativeAt ((CoefTail.sum (l₁ ++ l₂)).fn sign) lift x0,
        ∃ r₁ : RepresentativeAt ((CoefTail.sum l₁).fn sign) lift x0,
          ((CoefTail.sum l₁).fn sign).value r₁.representative =
            ((CoefTail.sum (l₁ ++ l₂)).fn sign).value r.representative) ∧
    (∀ r₁ : RepresentativeAt ((CoefTail.sum l₁).fn sign) lift x0,
        ∃ r : RepresentativeAt ((CoefTail.sum (l₁ ++ l₂)).fn sign) lift x0,
          ((CoefTail.sum (l₁ ++ l₂)).fn sign).value r.representative =
            ((CoefTail.sum l₁).fn sign).value r₁.representative) := by
  have hfn : ∀ xs : List (CoefTail C D p π), (CoefTail.sum xs).fn sign =
      lsumList (xs.map fun z => z.fn sign) := fun xs => coefTail_sum_fn xs sign
  have hz' : ∀ g ∈ l₂.map (fun z => z.fn sign), g = liftedConstant Tag (n + k) 0 := by
    intro g hg
    obtain ⟨z, hzmem, rfl⟩ := List.mem_map.mp hg
    exact hz z hzmem sign
  have hmap : (l₁ ++ l₂).map (fun z => z.fn sign) =
      (l₁.map fun z => z.fn sign) ++ (l₂.map fun z => z.fn sign) := List.map_append ..
  constructor
  · intro r
    have hmapFn : lsumList ((l₁ ++ l₂).map fun z => z.fn sign) =
        lsumList ((l₁.map fun z => z.fn sign) ++ (l₂.map fun z => z.fn sign)) :=
      congrArg lsumList hmap
    let rL : RepresentativeAt (lsumList ((l₁ ++ l₂).map fun z => z.fn sign)) lift x0 :=
      (repOf_fn_eq (hfn (l₁ ++ l₂)) r).choose
    have hrL : (lsumList ((l₁ ++ l₂).map fun z => z.fn sign)).value rL.representative =
        ((CoefTail.sum (l₁ ++ l₂)).fn sign).value r.representative :=
      (repOf_fn_eq (hfn (l₁ ++ l₂)) r).choose_spec
    let rL2 : RepresentativeAt
        (lsumList ((l₁.map fun z => z.fn sign) ++ (l₂.map fun z => z.fn sign))) lift x0 :=
      (repOf_fn_eq hmapFn rL).choose
    have hrL2 : (lsumList ((l₁.map fun z => z.fn sign) ++
        (l₂.map fun z => z.fn sign))).value rL2.representative =
        (lsumList ((l₁ ++ l₂).map fun z => z.fn sign)).value rL.representative :=
      (repOf_fn_eq hmapFn rL).choose_spec
    obtain ⟨r₁, hval⟩ :=
      lsumList_take (l₁.map fun z => z.fn sign) (l₂.map fun z => z.fn sign) hz' rL2
    let r₁' : RepresentativeAt ((CoefTail.sum l₁).fn sign) lift x0 :=
      (repOf_fn_eq (hfn l₁).symm r₁).choose
    have hr₁' : ((CoefTail.sum l₁).fn sign).value r₁'.representative =
        (lsumList (l₁.map fun z => z.fn sign)).value r₁.representative :=
      (repOf_fn_eq (hfn l₁).symm r₁).choose_spec
    exact ⟨r₁', by rw [hr₁', hval, hrL2, hrL]⟩
  · intro r₁
    have hmapFn : lsumList ((l₁ ++ l₂).map fun z => z.fn sign) =
        lsumList ((l₁.map fun z => z.fn sign) ++ (l₂.map fun z => z.fn sign)) :=
      congrArg lsumList hmap
    let rL : RepresentativeAt (lsumList (l₁.map fun z => z.fn sign)) lift x0 :=
      (repOf_fn_eq (hfn l₁) r₁).choose
    have hrL : (lsumList (l₁.map fun z => z.fn sign)).value rL.representative =
        ((CoefTail.sum l₁).fn sign).value r₁.representative :=
      (repOf_fn_eq (hfn l₁) r₁).choose_spec
    obtain ⟨r, hval⟩ :=
      lsumList_extend (l₂.map fun z => z.fn sign) hz' (l₁.map fun z => z.fn sign) rL
    let r2 : RepresentativeAt (lsumList ((l₁ ++ l₂).map fun z => z.fn sign)) lift x0 :=
      (repOf_fn_eq hmapFn.symm r).choose
    have hr2 : (lsumList ((l₁ ++ l₂).map fun z => z.fn sign)).value r2.representative =
        (lsumList ((l₁.map fun z => z.fn sign) ++ (l₂.map fun z => z.fn sign))).value
          r.representative :=
      (repOf_fn_eq hmapFn.symm r).choose_spec
    let r' : RepresentativeAt ((CoefTail.sum (l₁ ++ l₂)).fn sign) lift x0 :=
      (repOf_fn_eq (hfn (l₁ ++ l₂)).symm r2).choose
    have hr' : ((CoefTail.sum (l₁ ++ l₂)).fn sign).value r'.representative =
        (lsumList ((l₁ ++ l₂).map fun z => z.fn sign)).value r2.representative :=
      (repOf_fn_eq (hfn (l₁ ++ l₂)).symm r2).choose_spec
    exact ⟨r', by rw [hr', hr2, hval, hrL]⟩

/-- Adding the zero coefficient tail on the left does not change the values of
representatives. -/
private theorem sumCoef_zero_add {p : Fin m} {π : Space p.val}
    (X : CoefTail C D p π) (sign : Bool) (lift : Tag) (x0 : ComplexSpace (n + k)) :
    (∀ r : RepresentativeAt (((CoefTail.zero C D p π).add X).fn sign) lift x0,
        ∃ r₀ : RepresentativeAt (X.fn sign) lift x0,
          (X.fn sign).value r₀.representative =
            (((CoefTail.zero C D p π).add X).fn sign).value r.representative) ∧
    (∀ r₀ : RepresentativeAt (X.fn sign) lift x0,
        ∃ r : RepresentativeAt (((CoefTail.zero C D p π).add X).fn sign) lift x0,
          (((CoefTail.zero C D p π).add X).fn sign).value r.representative =
            (X.fn sign).value r₀.representative) := by
  have hfn : (((CoefTail.zero C D p π).add X).fn sign) =
      liftedAdd (liftedConstant Tag (n + k) 0) (X.fn sign) := by
    rw [coefTail_add_fn, coefTail_zero_fn]
  constructor
  · intro r
    let rL : RepresentativeAt (liftedAdd (liftedConstant Tag (n + k) 0) (X.fn sign)) lift x0 :=
      (repOf_fn_eq hfn r).choose
    have hrL : (liftedAdd (liftedConstant Tag (n + k) 0) (X.fn sign)).value rL.representative =
        (((CoefTail.zero C D p π).add X).fn sign).value r.representative :=
      (repOf_fn_eq hfn r).choose_spec
    have hval : (X.fn sign).value (liftAddSnd rL).representative =
        (liftedAdd (liftedConstant Tag (n + k) 0) (X.fn sign)).value rL.representative := by
      funext y
      show (X.fn sign).value rL.representative.repG y =
        (liftedConstant Tag (n + k) 0).value rL.representative.repF y +
          (X.fn sign).value rL.representative.repG y
      rw [show (liftedConstant Tag (n + k) 0).value rL.representative.repF y = (0 : ℂ) from rfl,
        zero_add]
    exact ⟨liftAddSnd rL, by rw [hval, hrL]⟩
  · intro r₀
    let rL : RepresentativeAt (liftedAdd (liftedConstant Tag (n + k) 0) (X.fn sign)) lift x0 :=
      addRepAt (F := liftedConstant Tag (n + k) 0) (G := X.fn sign)
        ⟨lift, trivial, rfl⟩ r₀
    have hval : (liftedAdd (liftedConstant Tag (n + k) 0) (X.fn sign)).value rL.representative =
        (X.fn sign).value r₀.representative := by
      funext y
      show (liftedConstant Tag (n + k) 0).value (lift : Tag) y +
          (X.fn sign).value r₀.representative y = (X.fn sign).value r₀.representative y
      rw [show (liftedConstant Tag (n + k) 0).value (lift : Tag) y = (0 : ℂ) from rfl, zero_add]
    let r' : RepresentativeAt (((CoefTail.zero C D p π).add X).fn sign) lift x0 :=
      (repOf_fn_eq hfn.symm rL).choose
    have hr' : (((CoefTail.zero C D p π).add X).fn sign).value r'.representative =
        (liftedAdd (liftedConstant Tag (n + k) 0) (X.fn sign)).value rL.representative :=
      (repOf_fn_eq hfn.symm rL).choose_spec
    exact ⟨r', by rw [hr', hval]⟩

/-- Below the cutoff, the finite sum of scaled powers and the exponential series
have the same coefficients. -/
private theorem coefAgree_sumSeries {s : TailSeries C D i hi} (pay : ∀ n, s.PowerControl n) (hs : s.Positive) {P : ℕ} {c : ℝ}
    (hPc : c < (P : ℝ) * min c (s.exists_lower hs).choose) :
    ((TailSeries.zero C D i hi).add (sumSeries s pay P)).CoefAgree (s.exp hs pay) c := by
  classical
  have hδpos : 0 < (s.exists_lower hs).choose := (s.exists_lower hs).choose_spec.1
  have hδle : ∀ a ∈ s.support, (s.exists_lower hs).choose ≤ a :=
    (s.exists_lower hs).choose_spec.2
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [zero_add_support, sumSeries_support, exp_support]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_, hm⟩
      by_contra hge
      push_neg at hge
      have h1 : (P : ℝ) * (s.exists_lower hs).choose ≤
          (m : ℝ) * (s.exists_lower hs).choose :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hge) hδpos.le
      have h2 : (m : ℝ) * (s.exists_lower hs).choose ≤ a :=
        TailSeries.pow_support_lower s hδle m (pay m) a hm
      have h3 : (P : ℝ) * min c (s.exists_lower hs).choose ≤
          (P : ℝ) * (s.exists_lower hs).choose :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg P)
      linarith
    · rintro ⟨m, _, hm⟩
      exact ⟨m, hm⟩
  · intro a haS ha sign lift x0
    have haP : a ∈ (sumSeries s pay P).support := by
      rwa [zero_add_support] at haS
    obtain ⟨m0, _, hmem0⟩ := (sumSeries_support s pay P a).mp haP
    have ha0 : 0 ≤ a := (TailSeries.pow s m0 (pay m0)).nonneg a hmem0
    -- the number of significant terms
    let K : ℕ := ⌊a / (s.exists_lower hs).choose⌋₊ + 1
    have hkdef : K = ⌊a / (s.exists_lower hs).choose⌋₊ + 1 := rfl
    have hkP : K ≤ P := by
      have hratio : a / (s.exists_lower hs).choose < (P : ℝ) := by
        rw [div_lt_iff₀ hδpos]
        have h3 : (P : ℝ) * min c (s.exists_lower hs).choose ≤
            (P : ℝ) * (s.exists_lower hs).choose :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg P)
        nlinarith
      have hfloor : ⌊a / (s.exists_lower hs).choose⌋₊ < P :=
        (Nat.floor_lt (div_nonneg ha0 hδpos.le)).mpr hratio
      exact Nat.succ_le_of_lt hfloor
    -- the split of the list of pieces at `K`
    have hrange : List.range P = List.range K ++ (List.range (P - K)).map (fun i => K + i) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkP]
      rw [List.range_add]
    have hL : (List.range P).map (fun m => (expPiece s pay m).coef a) =
        (List.range K).map (fun m => (expPiece s pay m).coef a) ++
          ((List.range (P - K)).map fun i => (expPiece s pay (K + i)).coef a) := by
      conv_lhs => rw [hrange]
      rw [List.map_append, List.map_map]
      rfl
    -- the pieces beyond `K` vanish at `a`
    have hz₂ : ∀ z ∈ ((List.range (P - K)).map fun i => (expPiece s pay (K + i)).coef a),
        ∀ sign, z.fn sign = liftedConstant Tag (n + k) 0 := by
      intro z hz sign
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
      have hlt : a < (K : ℝ) * (s.exists_lower hs).choose := by
        have h1 : a / (s.exists_lower hs).choose < (K : ℝ) := by
          have h2 := Nat.lt_floor_add_one (a / (s.exists_lower hs).choose)
          have hk : (K : ℝ) = (⌊a / (s.exists_lower hs).choose⌋₊ : ℝ) + 1 := by
            rw [hkdef]
            push_cast
            ring
          rw [hk]
          exact h2
        rwa [div_lt_iff₀ hδpos] at h1
      have hnotmem : a ∉ (TailSeries.pow s (K + j) (pay (K + j))).support := by
        intro hmem
        have h2 : ((K + j : ℕ) : ℝ) * (s.exists_lower hs).choose ≤ a :=
          TailSeries.pow_support_lower s hδle (K + j) (pay (K + j)) a hmem
        have h3 : (K : ℝ) * (s.exists_lower hs).choose ≤
            ((K + j : ℕ) : ℝ) * (s.exists_lower hs).choose := by
          refine mul_le_mul_of_nonneg_right ?_ hδpos.le
          push_cast
          have hnonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith
        linarith
      have hcoefzero : (expPiece s pay (K + j)).coef a =
          CoefTail.zero C D ⟨i.val + 1, hi⟩ (childPrefix i a) := by
        show ((TailSeries.pow s (K + j) (pay (K + j))).scale ((K + j).factorial : ℂ)⁻¹).coef a = _
        simp only [TailSeries.scale]
        rw [dif_neg hnotmem]
      rw [hcoefzero]
      exact congrFun (coefTail_zero_fn (p := ⟨i.val + 1, hi⟩) (π := childPrefix i a)) sign
    -- the two coefficient tails
    have hLz : ((TailSeries.zero C D i hi).add (sumSeries s pay P)).coef a =
        (CoefTail.zero C D ⟨i.val + 1, hi⟩ (childPrefix i a)).add
          (CoefTail.sum ((List.range P).map fun m => (expPiece s pay m).coef a)) := by
      show ((TailSeries.zero C D i hi).coef a).add ((sumSeries s pay P).coef a) = _
      rw [sumSeries_coef s pay P a]
      rfl
    have hE : (s.exp hs pay).coef a =
        CoefTail.sum ((List.range K).map fun m => (expPiece s pay m).coef a) := rfl
    have hfnL : ((((TailSeries.zero C D i hi).add (sumSeries s pay P)).coef a).fn sign) =
        ((CoefTail.zero C D ⟨i.val + 1, hi⟩ (childPrefix i a)).add
          (CoefTail.sum ((List.range P).map fun m => (expPiece s pay m).coef a))).fn sign :=
      congrArg (fun z => z.fn sign) hLz
    have hfnE : ((s.exp hs pay).coef a).fn sign =
        (CoefTail.sum ((List.range K).map fun m => (expPiece s pay m).coef a)).fn sign :=
      congrArg (fun z => z.fn sign) hE
    have hfnP : ((CoefTail.sum ((List.range P).map fun m => (expPiece s pay m).coef a)).fn sign) =
        (CoefTail.sum (((List.range K).map fun m => (expPiece s pay m).coef a) ++
          ((List.range (P - K)).map fun i => (expPiece s pay (K + i)).coef a))).fn sign := by
      rw [← hL]
    constructor
    · intro r
      let rA : RepresentativeAt
          (((CoefTail.zero C D ⟨i.val + 1, hi⟩ (childPrefix i a)).add
            (CoefTail.sum ((List.range P).map fun m => (expPiece s pay m).coef a))).fn sign) lift x0 :=
        (repOf_fn_eq hfnL r).choose
      have hrA : (((CoefTail.zero C D ⟨i.val + 1, hi⟩ (childPrefix i a)).add
            (CoefTail.sum ((List.range P).map fun m => (expPiece s pay m).coef a))).fn sign).value
            rA.representative =
          ((((TailSeries.zero C D i hi).add (sumSeries s pay P)).coef a).fn sign).value r.representative :=
        (repOf_fn_eq hfnL r).choose_spec
      obtain ⟨rB, hrB⟩ :=
        (sumCoef_zero_add (CoefTail.sum ((List.range P).map fun m => (expPiece s pay m).coef a))
          sign lift x0).1 rA
      let rB' : RepresentativeAt
          ((CoefTail.sum (((List.range K).map fun m => (expPiece s pay m).coef a) ++
            ((List.range (P - K)).map fun i => (expPiece s pay (K + i)).coef a))).fn sign) lift x0 :=
        (repOf_fn_eq hfnP rB).choose
      have hrB' : ((CoefTail.sum (((List.range K).map fun m => (expPiece s pay m).coef a) ++
            ((List.range (P - K)).map fun i => (expPiece s pay (K + i)).coef a))).fn sign).value
            rB'.representative =
          ((CoefTail.sum ((List.range P).map fun m => (expPiece s pay m).coef a)).fn sign).value
            rB.representative :=
        (repOf_fn_eq hfnP rB).choose_spec
      obtain ⟨rC, hrC⟩ :=
        (sumCoef_take_zero ((List.range K).map fun m => (expPiece s pay m).coef a)
          ((List.range (P - K)).map fun i => (expPiece s pay (K + i)).coef a) hz₂ sign lift x0).1 rB'
      let rF : RepresentativeAt (((s.exp hs pay).coef a).fn sign) lift x0 :=
        (repOf_fn_eq hfnE.symm rC).choose
      have hrF : (((s.exp hs pay).coef a).fn sign).value rF.representative =
          ((CoefTail.sum ((List.range K).map fun m => (expPiece s pay m).coef a)).fn sign).value
            rC.representative :=
        (repOf_fn_eq hfnE.symm rC).choose_spec
      exact ⟨rF, Filter.EventuallyEq.of_eq (hrF.trans (hrC.trans (hrB'.trans (hrB.trans hrA))))⟩
    · intro r'
      let rF : RepresentativeAt
          ((CoefTail.sum ((List.range K).map fun m => (expPiece s pay m).coef a)).fn sign) lift x0 :=
        (repOf_fn_eq hfnE r').choose
      have hrF : ((CoefTail.sum ((List.range K).map fun m => (expPiece s pay m).coef a)).fn sign).value
          rF.representative = (((s.exp hs pay).coef a).fn sign).value r'.representative :=
        (repOf_fn_eq hfnE r').choose_spec
      obtain ⟨rC, hrC⟩ :=
        (sumCoef_take_zero ((List.range K).map fun m => (expPiece s pay m).coef a)
          ((List.range (P - K)).map fun i => (expPiece s pay (K + i)).coef a) hz₂ sign lift x0).2 rF
      let rB' : RepresentativeAt
          ((CoefTail.sum ((List.range P).map fun m => (expPiece s pay m).coef a)).fn sign) lift x0 :=
        (repOf_fn_eq hfnP.symm rC).choose
      have hrB' : ((CoefTail.sum ((List.range P).map fun m => (expPiece s pay m).coef a)).fn sign).value
          rB'.representative =
          ((CoefTail.sum (((List.range K).map fun m => (expPiece s pay m).coef a) ++
            ((List.range (P - K)).map fun i => (expPiece s pay (K + i)).coef a))).fn sign).value
            rC.representative :=
        (repOf_fn_eq hfnP.symm rC).choose_spec
      obtain ⟨rB, hrB⟩ :=
        (sumCoef_zero_add (CoefTail.sum ((List.range P).map fun m => (expPiece s pay m).coef a))
          sign lift x0).2 rB'
      let rL : RepresentativeAt ((((TailSeries.zero C D i hi).add (sumSeries s pay P)).coef a).fn sign) lift x0 :=
        (repOf_fn_eq hfnL.symm rB).choose
      have hrL : ((((TailSeries.zero C D i hi).add (sumSeries s pay P)).coef a).fn sign).value
          rL.representative =
          (((CoefTail.zero C D ⟨i.val + 1, hi⟩ (childPrefix i a)).add
            (CoefTail.sum ((List.range P).map fun m => (expPiece s pay m).coef a))).fn sign).value
            rB.representative :=
        (repOf_fn_eq hfnL.symm rB).choose_spec
      exact ⟨rL, Filter.EventuallyEq.of_eq
        (hrF.symm.trans (hrC.symm.trans (hrB'.symm.trans (hrB.symm.trans hrL.symm))))⟩

end PrefixAgree


/- Proof sketch. Let `δ_s` be the chosen lower bound of the positive support and `P` the number of terms
below. The jets of `g` are at most a constant times `e^{-(min c δ_s - η) Y}`
(its `approx` at the cutoff `min c δ_s`, below which `s` has no terms; `η < min c δ_s`), so `|g| ≤ 1` beyond a
threshold and `exp g - ∑_{n<P} g^n/n!` has jets at most a constant times
`|g|^P`-type bounds `e^{-P(min c δ_s-η)Y} ≤ e^{-(c-Pη)Y}` (`P min c δ_s > c`) (Taylor remainder of `exp`, e.g.
`jetBound_exp_sub_taylor`, ExponentialMonomial/Pending/ExponentialRemainderJetBound.lean).
`∑_{n<P} g^n/n!` approximates `∑_{n<P} s^n/n!` with loss `Pη + δ/2` (`BandApprox.mul` with `B` and `hNW`
repeatedly, `scale`, `add`; powers of `s` are complete in representatives since products
and constants are), and that finite sum agrees with `s.exp hs` below `c` because
`(pow s n)` has support at least `n δ_s ≥ P δ_s > c` for `n ≥ P` (`pow_support_lower`):
`BandApprox.congr`.
Tools: thresholds are concatenations of comparison
lists; jet algebra `jetBound_add`, `jetBound_mul`, `jetBound_exp`, `jetBound_const_mul`
(ExponentialMonomial/Pending/JetBound*.lean), `JetBound.mono/of_le`; germ equality of jets
`complexIndependentJet_congr` (ImplicitRoots/Defects.lean) and `representative_jet_eq`
(PacketCalculus/LiftedEvaluation.lean); representatives of sums and products are
`AddRep`s (`liftedAdd`, PacketCalculus/ArithmeticCore.lean; `liftedMul`,
OwningSymbols/LiftedConstants.lean); a coefficient
outside the support vanishes on its domains (`TailSeries.absent_value`). -/
/-- The exponential of a band approximation of positive order approximates the
exponential series.
Source: 04-calculus.tex:315–354,407–429. -/
theorem BandApprox.exp {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} (hs : s.Positive) {N : ℕ} {η δ c : ℝ}
    (h : BandApprox A E g s N η c) (B : DifferentiatedPacketBounds A E)
    (hNW : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ W.derivatives)
    (hsc : s.RepComplete) (hη : 0 ≤ η) (hδ : 0 < δ)
    (hηc : η < c) (hηs : η < (s.exists_lower hs).choose) (pay : ∀ n, s.PowerControl n) :
    BandApprox A E (fun a sign z y => Complex.exp (g a sign z y)) (s.exp hs pay) N
      (s.expTerms hs c * η + δ) c := by
  have hδs : 0 < (s.exists_lower hs).choose := (s.exists_lower hs).choose_spec.1
  have hlow : ∀ a ∈ s.support, (s.exists_lower hs).choose ≤ a :=
    (s.exists_lower hs).choose_spec.2
  have hc : 0 < c := lt_of_le_of_lt hη hηc
  have hcst : 0 < min c (s.exists_lower hs).choose := lt_min hc hδs
  have hηcs : η < min c (s.exists_lower hs).choose := lt_min hηc hηs
  -- P = s.expTerms hs c satisfies c < P * min c δ_s
  have hPc : c < s.expTerms hs c * min c (s.exists_lower hs).choose := by
    have h1 : c / min c (s.exists_lower hs).choose <
        ⌊c / min c (s.exists_lower hs).choose⌋₊ + 1 :=
      Nat.lt_floor_add_one _
    have h2 : c / min c (s.exists_lower hs).choose *
        min c (s.exists_lower hs).choose = c :=
      div_mul_cancel₀ c hcst.ne'
    calc c = c / min c (s.exists_lower hs).choose * min c (s.exists_lower hs).choose :=
        h2.symm
      _ < (⌊c / min c (s.exists_lower hs).choose⌋₊ + 1) *
          min c (s.exists_lower hs).choose :=
          mul_lt_mul_of_pos_right h1 hcst
      _ = s.expTerms hs c * min c (s.exists_lower hs).choose := by
        have hE : s.expTerms hs c = ⌊c / min c (s.exists_lower hs).choose⌋₊ + 1 := rfl
        rw [hE, Nat.cast_add, Nat.cast_one]
  -- Piece 1: the exponential Taylor remainder vs the zero series (loss P * η)
  have hT := taylorRemainder_zeroApprox hs h hη hηc hηs (s.expTerms hs c) hPc
  -- Piece 2: the finite sum of scaled powers (per-piece losses folded)
  have hδ₀ : 0 < δ / ((s.expTerms hs c : ℝ) + 1) := by
    have h1 : 1 ≤ s.expTerms hs c := Nat.succ_le_succ (Nat.zero_le _)
    have h2 : (0:ℝ) < (s.expTerms hs c : ℝ) := by exact_mod_cast h1
    exact div_pos hδ (by linarith)
  have hfin := sumSeries_bandApprox pay h B hNW hη hδ₀ hc.le (s.expTerms hs c)
  -- The finite-sum function is the Taylor polynomial pointwise
  have hfinfun : ∀ a sign z y,
      ((List.range (s.expTerms hs c)).map fun m =>
        ((m.factorial : ℂ)⁻¹ * (g a sign z y) ^ m)).foldr (· + ·) 0 =
      exponentialTaylor (s.expTerms hs c) (g a sign z y) := by
    intro a sign z y
    rw [← sum_range_eq_foldr (fun m => (m.factorial : ℂ)⁻¹ * (g a sign z y) ^ m)]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [div_eq_inv_mul, mul_comm]
  -- Piece 2's loss (foldr max of per-piece losses) bounded by P * η + δ
  have hP1 : 1 ≤ s.expTerms hs c := Nat.succ_le_succ (Nat.zero_le _)
  have hPpos : (0 : ℝ) < (s.expTerms hs c : ℝ) := by exact_mod_cast hP1
  have hPnonneg : (0 : ℝ) ≤ (s.expTerms hs c : ℝ) := hPpos.le
  have hden : (0 : ℝ) < (s.expTerms hs c : ℝ) + 1 := by linarith
  have hloss2 : List.foldr max 0
      (List.map (pieceLoss η (δ / ((s.expTerms hs c : ℝ) + 1)))
        (List.range (s.expTerms hs c))) ≤ (s.expTerms hs c : ℝ) * η + δ := by
    refine foldr_max_le (B := (s.expTerms hs c : ℝ) * η + δ) ?_ ?_
    · have hp : 0 ≤ (s.expTerms hs c : ℝ) * η := mul_nonneg hPnonneg hη
      linarith
    · intro x hx
      obtain ⟨b, hb, hbx⟩ := List.mem_map.mp hx
      have hlt : b < s.expTerms hs c := List.mem_range.mp hb
      have hbR : (b : ℝ) ≤ (s.expTerms hs c : ℝ) := by exact_mod_cast hlt.le
      have hb1 : (b : ℝ) + 1 ≤ (s.expTerms hs c : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hηb : (b : ℝ) * η ≤ (s.expTerms hs c : ℝ) * η :=
        mul_le_mul_of_nonneg_right hbR hη
      have hδle : (b : ℝ) * (δ / ((s.expTerms hs c : ℝ) + 1)) ≤ δ := by
        have hb' : (b : ℝ) ≤ (s.expTerms hs c : ℝ) - 1 := by linarith
        have h1 : (b : ℝ) * (δ / ((s.expTerms hs c : ℝ) + 1)) ≤
            ((s.expTerms hs c : ℝ) - 1) * (δ / ((s.expTerms hs c : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hb' (div_nonneg hδ.le hden.le)
        have h2 : ((s.expTerms hs c : ℝ) - 1) * (δ / ((s.expTerms hs c : ℝ) + 1)) ≤ δ := by
          have hq : δ / ((s.expTerms hs c : ℝ) + 1) * ((s.expTerms hs c : ℝ) + 1) = δ :=
            div_mul_cancel₀ δ hden.ne'
          nlinarith [hδ, hPpos, hq]
        linarith
      rw [show x = pieceLoss η (δ / ((s.expTerms hs c : ℝ) + 1)) b from hbx.symm]
      have hpiece : pieceLoss η (δ / ((s.expTerms hs c : ℝ) + 1)) b =
          (b : ℝ) * η + (b : ℝ) * (δ / ((s.expTerms hs c : ℝ) + 1)) := rfl
      rw [hpiece]
      linarith
  -- Piece 1 at the final loss
  have hT' : BandApprox A E
      (fun a sign z y => Complex.exp (g a sign z y) -
        exponentialTaylor (s.expTerms hs c) (g a sign z y))
      (TailSeries.zero C D i hi) N ((s.expTerms hs c : ℝ) * η + δ) c :=
    BandApprox.mono' hT (le_refl N) (by linarith [hδ]) (le_refl c)
  -- Piece 2 at the final loss
  have hfin' : BandApprox A E
      (fun a sign z y =>
        List.foldr (fun x1 x2 => x1 + x2) 0
          (List.map (fun m => (m.factorial : ℂ)⁻¹ * (g a sign z y) ^ m)
            (List.range (s.expTerms hs c))))
      (sumSeries s pay (s.expTerms hs c)) N ((s.expTerms hs c : ℝ) * η + δ) c :=
    BandApprox.mono' hfin (le_refl N) hloss2 (le_refl c)
  -- The finite sum is complete in representatives
  have hrc : (sumSeries s pay (s.expTerms hs c)).RepComplete :=
    repComplete_foldAdd (fun m => expPiece s pay m) (fun m => repComplete_scaled_pow s pay m)
      (List.range (s.expTerms hs c))
  -- The two pieces add up to the exponential
  have hadd := BandApprox.add hT' hfin' repComplete_zero hrc
  -- Below the cutoff the finite sum agrees with the exponential series
  refine BandApprox.congr hadd ?_ (coefAgree_sumSeries pay hs hPc)
  intro a sign z hz
  exact Filter.EventuallyEq.of_eq (funext fun y => by
    rw [hfinfun a sign z y]
    ring)

end Hilbert16.OwningSymbols
