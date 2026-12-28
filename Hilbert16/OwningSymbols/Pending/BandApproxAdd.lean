import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.PacketCalculus.AmbientJetProducts
import Hilbert16.PacketCalculus.ArithmeticCore
/-!
# Sums of band approximations

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Set Filter

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}

private theorem support_add (x y : TailSeries C D i hi) :
    (x.add y).support = x.support ∪ y.support := rfl

private theorem coef_fn_add (x y : TailSeries C D i hi) (a : ℝ) (sign : Bool) :
    ((x.add y).coef a).fn sign =
      liftedAdd ((x.coef a).fn sign) ((y.coef a).fn sign) := rfl

private theorem terms_add (x y : TailSeries C D i hi) (c : ℝ) :
    (x.add y).terms c = x.terms c ∪ y.terms c := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨hs, hlt⟩ := (TailSeries.mem_terms _ c a).mp ha
    rcases (support_add x y ▸ hs) with hx | hy
    · exact Finset.mem_union.mpr (Or.inl ((TailSeries.mem_terms _ c a).mpr ⟨hx, hlt⟩))
    · exact Finset.mem_union.mpr (Or.inr ((TailSeries.mem_terms _ c a).mpr ⟨hy, hlt⟩))
  · intro ha
    rcases Finset.mem_union.mp ha with hx | hy
    · obtain ⟨hs, hlt⟩ := (TailSeries.mem_terms _ c a).mp hx
      exact (TailSeries.mem_terms _ c a).mpr ⟨support_add x y ▸ (Or.inl hs), hlt⟩
    · obtain ⟨hs, hlt⟩ := (TailSeries.mem_terms _ c a).mp hy
      exact (TailSeries.mem_terms _ c a).mpr ⟨support_add x y ▸ (Or.inr hs), hlt⟩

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

/-- Jets at a point depend only on the germ. -/
private theorem JetBound.of_eventuallyEq {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {N : ℕ} {B : ℝ} (h : f =ᶠ[nhds x] g) (hf : JetBound f x N B) :
    JetBound g x N B := by
  intro w hw
  have hjet : complexIndependentJet w f x = complexIndependentJet w g x :=
    (Hilbert16.Blueprint.complexIndependentJet_eventuallyEq h w).self_of_nhds
  rw [← hjet]
  exact hf w hw

private theorem JetBound.of_eventually_zero {d : ℕ} {f : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {N : ℕ} (h : f =ᶠ[nhds x] fun _ => (0 : ℂ)) : JetBound f x N 0 := by
  intro w hw
  have hjet : complexIndependentJet w f x =
      complexIndependentJet w (fun _ : ComplexSpace d => (0 : ℂ)) x :=
    (Hilbert16.Blueprint.complexIndependentJet_eventuallyEq h w).self_of_nhds
  rw [hjet, complexIndependentJet_zero, norm_zero]

private theorem jetBound_add_bound {d : ℕ} {f g : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {x : ComplexSpace d} (hx : x ∈ U) {N : ℕ}
    {A B : ℝ} (hfA : JetBound f x N A) (hgB : JetBound g x N B) :
    JetBound (fun y => f y + g y) x N (A + B) := by
  intro w hw
  rw [independentJet_add hU hf hg w hx]
  exact (norm_add_le _ _).trans (add_le_add (hfA w hw) (hgB w hw))

private theorem JetBound.factor_add {d : ℕ} {f : ComplexSpace d → ℂ} {x : ComplexSpace d}
    {N : ℕ} {A B E : ℝ} (hf : JetBound f x N (A * E + B * E)) :
    JetBound f x N ((A + B) * E) :=
  JetBound.mono (le_of_eq (add_mul A B E).symm) hf

private theorem representative_value_eventuallyEq {d : ℕ} (g : LiftedFunction Tag d)
    {lift : Tag} {x : ComplexSpace d} (r s : RepresentativeAt g lift x) :
    g.value r.representative =ᶠ[nhds x] g.value s.representative := by
  filter_upwards [(g.domain_open r.representative).mem_nhds r.contains,
    (g.domain_open s.representative).mem_nhds s.contains] with y hyr hys
  exact g.overlap r.representative s.representative
    (r.same_lift.trans s.same_lift.symm) ⟨hyr, hys⟩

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

private theorem bandWeight_contDiffOn {sign : Bool} {lift : Tag} {x : ComplexSpace (n + k)}
    (ρ : RepresentativeAt (C.logarithm sign i i) lift x) (a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (bandWeight ρ a)
      ((C.logarithm sign i i).domain ρ.representative) := by
  unfold bandWeight
  exact (((contDiffOn_const (c := -(a : ℂ))).mul
      (((C.logarithm sign i i).smooth ρ.representative).cexp)).cexp)

private theorem absent_jetBound_zero (s : TailSeries C D i hi) {a : ℝ} (ha : a ∉ s.support)
    (sign : Bool) {lift : Tag} {x : ComplexSpace (n + k)}
    (r : RepresentativeAt ((s.coef a).fn sign) lift x) (N : ℕ) :
    JetBound (((s.coef a).fn sign).value r.representative) x N 0 := by
  apply JetBound.of_eventually_zero
  filter_upwards [(((s.coef a).fn sign).domain_open r.representative).mem_nhds r.contains]
    with y hy
  exact s.absent_value a ha sign r.representative y hy

private theorem coefGrowth_or_zero
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ} {s : TailSeries C D i hi} {N : ℕ}
    {η cmax : ℝ} (h : BandApprox A E g s N η cmax) (hc : s.RepComplete) {t : ℝ}
    (hlt : t < cmax) :
    ∃ (G : ℝ) (H : RateThreshold m), FamilyThreshold A H ∧
      ∀ a sign z, z ∈ bandFringe A E a sign i →
        H.Ready (A.test a).path z.re →
        ∀ r : RepresentativeAt ((s.coef t).fn sign) ((E a).lift sign ⟨i.val + 1, hi⟩)
          ((A.test a).input z),
          JetBound (((s.coef t).fn sign).value r.representative) ((A.test a).input z) N
            (G * Real.exp (η * (((A.test a).geometry.determination sign i).scale i z).re)) := by
  classical
  by_cases ht : t ∈ s.support
  · exact h.coef_growth t ht hlt
  · refine ⟨0, ⟨[]⟩, ?_, ?_⟩
    · intro e he
      cases he
    · intro a sign z hz _ r
      exact JetBound.mono (le_of_eq (zero_mul _).symm) (absent_jetBound_zero s ht sign r N)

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

private theorem remainder_contDiffOn {sign : Bool} {g : ComplexSpace (n + k) → ℂ}
    {U : Set (ComplexSpace (n + k))} (_hU : IsOpen U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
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
  have hgD : ContDiffOn ℝ (⊤ : ℕ∞) g D := hg.mono hDU
  have hterm : ∀ c' ∈ T.attach, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => bandWeight ρ c'.1 y * (f c'.1 c'.2).value (r c'.1 c'.2).representative y) D := by
    intro c' _
    exact ((bandWeight_contDiffOn ρ c'.1).mono hDlog).mul
      (((f c'.1 c'.2).smooth (r c'.1 c'.2).representative).mono (hDcoef c'.1 c'.2))
  exact hgD.sub (ContDiffOn.sum hterm)

/- Proof sketch. Coefficient of `s₁.add s₂` at `a` is `(s₁.coef a).add (s₂.coef a)`, whose function is
`liftedAdd` of the two; a representative at a lift is the `AddRep` of representatives of
both at that lift (from `reps` inside the support, from `RepComplete` outside, where the
value vanishes near the point). Growth `G₁ + G₂` (an absent coefficient has zero jets: it
vanishes on an open domain). `approx`: `terms (s₁.add s₂) c = terms s₁ c ∪ terms s₂ c`;
split the sum, drop vanishing absent summands near the point, and the remainder is the sum
of the two remainders; prefactor `K₁ + K₂`, concatenated thresholds.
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
/-- The sum of two band approximations approximates the sum of the series. -/
theorem BandApprox.add {g₁ g₂ : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s₁ s₂ : TailSeries C D i hi} {N : ℕ} {η c : ℝ}
    (h₁ : BandApprox A E g₁ s₁ N η c) (h₂ : BandApprox A E g₂ s₂ N η c)
    (hc₁ : s₁.RepComplete) (hc₂ : s₂.RepComplete) :
    BandApprox A E (fun a sign z y => g₁ a sign z y + g₂ a sign z y) (s₁.add s₂) N η c := by
  classical
  refine ⟨?smooth, ?reps, ?coef_growth, ?approx⟩
  · intro a sign z hz
    obtain ⟨U₁, hU₁, hx₁, hg₁⟩ := h₁.smooth a sign z hz
    obtain ⟨U₂, hU₂, hx₂, hg₂⟩ := h₂.smooth a sign z hz
    exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hx₁, hx₂⟩,
      (hg₁.mono Set.inter_subset_left).add (hg₂.mono Set.inter_subset_right)⟩
  · intro t ht hlt a sign z hz
    let x0 := (A.test a).input z
    let liftC := (E a).lift sign ⟨i.val + 1, hi⟩
    exact ⟨addRepAt
      (Classical.choice <|
        if h : t ∈ s₁.support then h₁.reps t h hlt a sign z hz
        else hc₁ t h sign liftC x0)
      (Classical.choice <|
        if h : t ∈ s₂.support then h₂.reps t h hlt a sign z hz
        else hc₂ t h sign liftC x0)⟩
  · intro t ht hlt
    obtain ⟨G₁, H₁, hFT₁, hB₁⟩ := coefGrowth_or_zero h₁ hc₁ hlt
    obtain ⟨G₂, H₂, hFT₂, hB₂⟩ := coefGrowth_or_zero h₂ hc₂ hlt
    refine ⟨G₁ + G₂, ⟨H₁.comparisons ++ H₂.comparisons⟩, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hFT₁ e he
      · exact hFT₂ e he
    · intro a sign z hz hr r
      have hr₁ : H₁.Ready (A.test a).path z.re :=
        fun e he => hr e (List.mem_append_left _ he)
      have hr₂ : H₂.Ready (A.test a).path z.re :=
        fun e he => hr e (List.mem_append_right _ he)
      let x0 := (A.test a).input z
      let liftC := (E a).lift sign ⟨i.val + 1, hi⟩
      let f₁ := (s₁.coef t).fn sign
      let f₂ := (s₂.coef t).fn sign
      let ρ₁ : RepresentativeAt f₁ liftC x0 := Classical.choice <|
        if h : t ∈ s₁.support then h₁.reps t h hlt a sign z hz else hc₁ t h sign liftC x0
      let ρ₂ : RepresentativeAt f₂ liftC x0 := Classical.choice <|
        if h : t ∈ s₂.support then h₂.reps t h hlt a sign z hz else hc₂ t h sign liftC x0
      have hb₁ := hB₁ a sign z hz hr₁ ρ₁
      have hb₂ := hB₂ a sign z hz hr₂ ρ₂
      let D := f₁.domain ρ₁.representative ∩ f₂.domain ρ₂.representative
      have hD : IsOpen D := (f₁.domain_open _).inter (f₂.domain_open _)
      have hxD : x0 ∈ D := ⟨ρ₁.contains, ρ₂.contains⟩
      have hsum := jetBound_add_bound hD
        ((f₁.smooth ρ₁.representative).mono Set.inter_subset_left)
        ((f₂.smooth ρ₂.representative).mono Set.inter_subset_right) hxD hb₁ hb₂
      have hfun : (liftedAdd f₁ f₂).value (addRepAt ρ₁ ρ₂).representative =
          fun y => f₁.value ρ₁.representative y + f₂.value ρ₂.representative y := by
        funext y
        exact addRepAt_value ρ₁ ρ₂ y
      have hrep := representative_value_eventuallyEq (liftedAdd f₁ f₂) r (addRepAt ρ₁ ρ₂)
      have heq : (fun y => f₁.value ρ₁.representative y + f₂.value ρ₂.representative y) =ᶠ[nhds x0]
          (((s₁.add s₂).coef t).fn sign).value r.representative :=
        (EventuallyEq.of_eq hfun).symm.trans hrep.symm
      exact JetBound.factor_add (JetBound.of_eventuallyEq heq hsum)
  · intro c0 hc0
    obtain ⟨K₁, H₁, hFT₁, hA₁⟩ := h₁.approx c0 hc0
    obtain ⟨K₂, H₂, hFT₂, hA₂⟩ := h₂.approx c0 hc0
    refine ⟨K₁ + K₂, ⟨H₁.comparisons ++ H₂.comparisons⟩, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hFT₁ e he
      · exact hFT₂ e he
    · intro a sign z hz hr ρ r
      have hr₁ : H₁.Ready (A.test a).path z.re :=
        fun e he => hr e (List.mem_append_left _ he)
      have hr₂ : H₂.Ready (A.test a).path z.re :=
        fun e he => hr e (List.mem_append_right _ he)
      let x0 := (A.test a).input z
      let liftC := (E a).lift sign ⟨i.val + 1, hi⟩
      let T := (s₁.add s₂).terms c0
      let T₁ := s₁.terms c0
      let T₂ := s₂.terms c0
      have hT : T = T₁ ∪ T₂ := terms_add s₁ s₂ c0
      let r1 : ∀ t ∈ T₁, RepresentativeAt ((s₁.coef t).fn sign) liftC x0 := fun t ht =>
        Classical.choice <| by
          obtain ⟨hs, hlt⟩ := (TailSeries.mem_terms s₁ c0 t).mp ht
          exact h₁.reps t hs (lt_of_lt_of_le hlt hc0) a sign z hz
      let r2 : ∀ t ∈ T₂, RepresentativeAt ((s₂.coef t).fn sign) liftC x0 := fun t ht =>
        Classical.choice <| by
          obtain ⟨hs, hlt⟩ := (TailSeries.mem_terms s₂ c0 t).mp ht
          exact h₂.reps t hs (lt_of_lt_of_le hlt hc0) a sign z hz
      have ρ1_ex : ∀ t ∈ T, ∃ ρ1 : RepresentativeAt ((s₁.coef t).fn sign) liftC x0,
          (∀ h : t ∈ T₁, ((s₁.coef t).fn sign).value ρ1.representative =
            ((s₁.coef t).fn sign).value (r1 t h).representative) ∧
          (t ∉ s₁.support → ((s₁.coef t).fn sign).value ρ1.representative =ᶠ[nhds x0]
            fun _ => (0 : ℂ)) := by
        intro t ht
        by_cases hmem : t ∈ T₁
        · refine ⟨r1 t hmem, ?_, ?_⟩
          · intro h
            rw [proof_irrel hmem h]
          · intro hnot
            exact absurd ((TailSeries.mem_terms s₁ c0 t).mp hmem).1 hnot
        · have hlt : t < c0 := ((TailSeries.mem_terms (s₁.add s₂) c0 t).mp ht).2
          have hnots : t ∉ s₁.support := by
            intro hs
            exact hmem ((TailSeries.mem_terms s₁ c0 t).mpr ⟨hs, hlt⟩)
          let ρa := Classical.choice (hc₁ t hnots sign liftC x0)
          refine ⟨ρa, ?_, ?_⟩
          · intro h
            exact absurd h hmem
          · intro _
            filter_upwards [(((s₁.coef t).fn sign).domain_open ρa.representative).mem_nhds
              ρa.contains] with y hy
            exact s₁.absent_value t hnots sign ρa.representative y hy
      have ρ2_ex : ∀ t ∈ T, ∃ ρ2 : RepresentativeAt ((s₂.coef t).fn sign) liftC x0,
          (∀ h : t ∈ T₂, ((s₂.coef t).fn sign).value ρ2.representative =
            ((s₂.coef t).fn sign).value (r2 t h).representative) ∧
          (t ∉ s₂.support → ((s₂.coef t).fn sign).value ρ2.representative =ᶠ[nhds x0]
            fun _ => (0 : ℂ)) := by
        intro t ht
        by_cases hmem : t ∈ T₂
        · refine ⟨r2 t hmem, ?_, ?_⟩
          · intro h
            rw [proof_irrel hmem h]
          · intro hnot
            exact absurd ((TailSeries.mem_terms s₂ c0 t).mp hmem).1 hnot
        · have hlt : t < c0 := ((TailSeries.mem_terms (s₁.add s₂) c0 t).mp ht).2
          have hnots : t ∉ s₂.support := by
            intro hs
            exact hmem ((TailSeries.mem_terms s₂ c0 t).mpr ⟨hs, hlt⟩)
          let ρa := Classical.choice (hc₂ t hnots sign liftC x0)
          refine ⟨ρa, ?_, ?_⟩
          · intro h
            exact absurd h hmem
          · intro _
            filter_upwards [(((s₂.coef t).fn sign).domain_open ρa.representative).mem_nhds
              ρa.contains] with y hy
            exact s₂.absent_value t hnots sign ρa.representative y hy
      let ρ1 : ∀ t ∈ T, RepresentativeAt ((s₁.coef t).fn sign) liftC x0 :=
        fun t ht => (ρ1_ex t ht).choose
      let ρ2 : ∀ t ∈ T, RepresentativeAt ((s₂.coef t).fn sign) liftC x0 :=
        fun t ht => (ρ2_ex t ht).choose
      have ρ1_spec : ∀ t (ht : t ∈ T),
          (∀ h : t ∈ T₁, ((s₁.coef t).fn sign).value (ρ1 t ht).representative =
            ((s₁.coef t).fn sign).value (r1 t h).representative) ∧
          (t ∉ s₁.support → ((s₁.coef t).fn sign).value (ρ1 t ht).representative =ᶠ[nhds x0]
            fun _ => (0 : ℂ)) := fun t ht => (ρ1_ex t ht).choose_spec
      have ρ2_spec : ∀ t (ht : t ∈ T),
          (∀ h : t ∈ T₂, ((s₂.coef t).fn sign).value (ρ2 t ht).representative =
            ((s₂.coef t).fn sign).value (r2 t h).representative) ∧
          (t ∉ s₂.support → ((s₂.coef t).fn sign).value (ρ2 t ht).representative =ᶠ[nhds x0]
            fun _ => (0 : ℂ)) := fun t ht => (ρ2_ex t ht).choose_spec
      let FS : ℝ → ComplexSpace (n + k) → ℂ := fun t =>
        if h : t ∈ T then fun y => bandWeight ρ t y *
          (((s₁.add s₂).coef t).fn sign).value (r t h).representative y
        else fun _ => 0
      let F1 : ℝ → ComplexSpace (n + k) → ℂ := fun t =>
        if h : t ∈ T₁ then fun y => bandWeight ρ t y *
          ((s₁.coef t).fn sign).value (r1 t h).representative y
        else fun _ => 0
      let F2 : ℝ → ComplexSpace (n + k) → ℂ := fun t =>
        if h : t ∈ T₂ then fun y => bandWeight ρ t y *
          ((s₂.coef t).fn sign).value (r2 t h).representative y
        else fun _ => 0
      have hval : ∀ t (ht : t ∈ T),
          (((s₁.add s₂).coef t).fn sign).value (r t ht).representative =ᶠ[nhds x0]
            fun y => ((s₁.coef t).fn sign).value (ρ1 t ht).representative y +
              ((s₂.coef t).fn sign).value (ρ2 t ht).representative y := by
        intro t ht
        have hrep := representative_value_eventuallyEq
          (liftedAdd ((s₁.coef t).fn sign) ((s₂.coef t).fn sign)) (r t ht)
          (addRepAt (ρ1 t ht) (ρ2 t ht))
        have hfun : (liftedAdd ((s₁.coef t).fn sign) ((s₂.coef t).fn sign)).value
            (addRepAt (ρ1 t ht) (ρ2 t ht)).representative =
            fun y => ((s₁.coef t).fn sign).value (ρ1 t ht).representative y +
              ((s₂.coef t).fn sign).value (ρ2 t ht).representative y := by
          funext y
          exact addRepAt_value (ρ1 t ht) (ρ2 t ht) y
        exact hrep.trans (EventuallyEq.of_eq hfun)
      have hzero1 : ∀ t (ht : t ∈ T), t ∉ s₁.support →
          (fun y => bandWeight ρ t y *
            ((s₁.coef t).fn sign).value (ρ1 t ht).representative y) =ᶠ[nhds x0]
            fun _ => (0 : ℂ) := by
        intro t ht hnot
        refine ((ρ1_spec t ht).2 hnot).mul_left.trans (EventuallyEq.of_eq ?_)
        funext y
        simp
      have hzero2 : ∀ t (ht : t ∈ T), t ∉ s₂.support →
          (fun y => bandWeight ρ t y *
            ((s₂.coef t).fn sign).value (ρ2 t ht).representative y) =ᶠ[nhds x0]
            fun _ => (0 : ℂ) := by
        intro t ht hnot
        refine ((ρ2_spec t ht).2 hnot).mul_left.trans (EventuallyEq.of_eq ?_)
        funext y
        simp
      have hsplit : ∀ t ∈ T, FS t =ᶠ[nhds x0] fun y => F1 t y + F2 t y := by
        intro t ht
        have hFS : FS t = fun y => bandWeight ρ t y *
            (((s₁.add s₂).coef t).fn sign).value (r t ht).representative y := by
          unfold FS
          rw [dite_eq_left ht]
        rw [hFS]
        have hW : (fun y => bandWeight ρ t y *
            (((s₁.add s₂).coef t).fn sign).value (r t ht).representative y) =ᶠ[nhds x0]
            fun y => bandWeight ρ t y * ((s₁.coef t).fn sign).value (ρ1 t ht).representative y +
              bandWeight ρ t y * ((s₂.coef t).fn sign).value (ρ2 t ht).representative y := by
          refine ((hval t ht).mul_left (f₃ := fun y => bandWeight ρ t y)).trans
            (EventuallyEq.of_eq ?_)
          funext y
          rw [Pi.mul_apply, mul_add]
        refine hW.trans ?_
        have h1 : (fun y => bandWeight ρ t y *
            ((s₁.coef t).fn sign).value (ρ1 t ht).representative y) =ᶠ[nhds x0] F1 t := by
          by_cases hmem : t ∈ T₁
          · apply EventuallyEq.of_eq
            funext y
            have hv := (ρ1_spec t ht).1 hmem
            simp [F1, hmem, hv]
          · have hlt : t < c0 := ((TailSeries.mem_terms (s₁.add s₂) c0 t).mp ht).2
            have hnots : t ∉ s₁.support := by
              intro hs
              exact hmem ((TailSeries.mem_terms s₁ c0 t).mpr ⟨hs, hlt⟩)
            have hF : F1 t = fun _ => (0 : ℂ) := by
              funext y
              simp [F1, hmem]
            simpa [hF] using hzero1 t ht hnots
        have h2 : (fun y => bandWeight ρ t y *
            ((s₂.coef t).fn sign).value (ρ2 t ht).representative y) =ᶠ[nhds x0] F2 t := by
          by_cases hmem : t ∈ T₂
          · apply EventuallyEq.of_eq
            funext y
            have hv := (ρ2_spec t ht).1 hmem
            simp [F2, hmem, hv]
          · have hlt : t < c0 := ((TailSeries.mem_terms (s₁.add s₂) c0 t).mp ht).2
            have hnots : t ∉ s₂.support := by
              intro hs
              exact hmem ((TailSeries.mem_terms s₂ c0 t).mpr ⟨hs, hlt⟩)
            have hF : F2 t = fun _ => (0 : ℂ) := by
              funext y
              simp [F2, hmem]
            simpa [hF] using hzero2 t ht hnots
        exact h1.add h2
      have hsumFS : (fun y => ∑ c' ∈ T.attach, bandWeight ρ c'.1 y *
          (((s₁.add s₂).coef c'.1).fn sign).value (r c'.1 c'.2).representative y) =
          fun y => ∑ t ∈ T, FS t y := by
        funext y
        rw [← Finset.sum_attach T (fun t => FS t y)]
        refine Finset.sum_congr rfl ?_
        intro c' _
        unfold FS
        rw [dite_eq_left c'.property]
      have hsumF1 : (fun y => ∑ t ∈ T, F1 t y) =
          fun y => ∑ c' ∈ T₁.attach, bandWeight ρ c'.1 y *
            ((s₁.coef c'.1).fn sign).value (r1 c'.1 c'.2).representative y := by
        funext y
        have hcut : (∑ t ∈ T, F1 t y) = ∑ t ∈ T₁, F1 t y := by
          rw [hT]
          refine Finset.sum_union_eq_left ?_
          intro t _ hnot
          simp [F1, hnot]
        rw [hcut, ← Finset.sum_attach T₁ (fun t => F1 t y)]
        refine Finset.sum_congr rfl ?_
        intro c' _
        unfold F1
        rw [dite_eq_left c'.property]
      have hsumF2 : (fun y => ∑ t ∈ T, F2 t y) =
          fun y => ∑ c' ∈ T₂.attach, bandWeight ρ c'.1 y *
            ((s₂.coef c'.1).fn sign).value (r2 c'.1 c'.2).representative y := by
        funext y
        have hcut : (∑ t ∈ T, F2 t y) = ∑ t ∈ T₂, F2 t y := by
          rw [hT, Finset.union_comm]
          refine Finset.sum_union_eq_left ?_
          intro t _ hnot
          simp [F2, hnot]
        rw [hcut, ← Finset.sum_attach T₂ (fun t => F2 t y)]
        refine Finset.sum_congr rfl ?_
        intro c' _
        unfold F2
        rw [dite_eq_left c'.property]
      have hterms : (fun y => ∑ c' ∈ T.attach, bandWeight ρ c'.1 y *
          (((s₁.add s₂).coef c'.1).fn sign).value (r c'.1 c'.2).representative y) =ᶠ[nhds x0]
          fun y => (∑ c' ∈ T₁.attach, bandWeight ρ c'.1 y *
            ((s₁.coef c'.1).fn sign).value (r1 c'.1 c'.2).representative y) +
            ∑ c' ∈ T₂.attach, bandWeight ρ c'.1 y *
              ((s₂.coef c'.1).fn sign).value (r2 c'.1 c'.2).representative y := by
        refine (EventuallyEq.of_eq hsumFS).trans ?_
        refine (sum_fn_eventuallyEq hsplit).trans ?_
        refine (EventuallyEq.of_eq ?_).trans ((EventuallyEq.of_eq hsumF1).add
          (EventuallyEq.of_eq hsumF2))
        funext y
        exact Finset.sum_add_distrib
      let term1 : ComplexSpace (n + k) → ℂ := fun y => ∑ c' ∈ T₁.attach, bandWeight ρ c'.1 y *
        ((s₁.coef c'.1).fn sign).value (r1 c'.1 c'.2).representative y
      let term2 : ComplexSpace (n + k) → ℂ := fun y => ∑ c' ∈ T₂.attach, bandWeight ρ c'.1 y *
        ((s₂.coef c'.1).fn sign).value (r2 c'.1 c'.2).representative y
      let rem1 : ComplexSpace (n + k) → ℂ := fun y => g₁ a sign z y - term1 y
      let rem2 : ComplexSpace (n + k) → ℂ := fun y => g₂ a sign z y - term2 y
      have hgoal : (fun y => g₁ a sign z y + g₂ a sign z y - ∑ c' ∈ T.attach,
          bandWeight ρ c'.1 y *
            (((s₁.add s₂).coef c'.1).fn sign).value (r c'.1 c'.2).representative y) =ᶠ[nhds x0]
          fun y => rem1 y + rem2 y := by
        refine ((EventuallyEq.refl (nhds x0) (fun y => g₁ a sign z y + g₂ a sign z y)).sub
          hterms).trans (EventuallyEq.of_eq ?_)
        funext y
        rw [Pi.sub_apply]
        set gA : ℂ := g₁ a sign z y
        set gB : ℂ := g₂ a sign z y
        set sA : ℂ := ∑ c' ∈ T₁.attach, bandWeight ρ c'.1 y *
          ((s₁.coef c'.1).fn sign).value (r1 c'.1 c'.2).representative y
        set sB : ℂ := ∑ c' ∈ T₂.attach, bandWeight ρ c'.1 y *
          ((s₂.coef c'.1).fn sign).value (r2 c'.1 c'.2).representative y
        change gA + gB - (sA + sB) = (gA - sA) + (gB - sB)
        calc
          gA + gB - (sA + sB) = gA + gB + -(sA + sB) := by rw [sub_eq_add_neg]
          _ = gA + gB + (-sA + -sB) := by rw [neg_add]
          _ = gA + (gB + (-sA + -sB)) := by rw [add_assoc]
          _ = gA + ((gB + -sA) + -sB) := by conv_lhs => rhs; rw [← add_assoc]
          _ = gA + ((-sA + gB) + -sB) := by conv_lhs => rhs; lhs; rw [add_comm]
          _ = gA + (-sA + (gB + -sB)) := by conv_lhs => rhs; rw [add_assoc]
          _ = gA + -sA + (gB + -sB) := by rw [← add_assoc]
          _ = (gA - sA) + (gB - sB) := by rw [← sub_eq_add_neg, ← sub_eq_add_neg]
      obtain ⟨U₁, hU₁, hxU₁, hg₁⟩ := h₁.smooth a sign z hz
      obtain ⟨U₂, hU₂, hxU₂, hg₂⟩ := h₂.smooth a sign z hz
      let Dlog := (C.logarithm sign i i).domain ρ.representative
      let D₁ : Set (ComplexSpace (n + k)) := U₁ ∩ Dlog ∩
        ⋂ (c' : {a // a ∈ T₁}), ((s₁.coef c'.1).fn sign).domain (r1 c'.1 c'.2).representative
      let D₂ : Set (ComplexSpace (n + k)) := U₂ ∩ Dlog ∩
        ⋂ (c' : {a // a ∈ T₂}), ((s₂.coef c'.1).fn sign).domain (r2 c'.1 c'.2).representative
      have hD₁o : IsOpen D₁ :=
        ((hU₁.inter ((C.logarithm sign i i).domain_open ρ.representative)).inter
          (isOpen_iInter_of_finite fun c' =>
            ((s₁.coef c'.1).fn sign).domain_open (r1 c'.1 c'.2).representative))
      have hD₂o : IsOpen D₂ :=
        ((hU₂.inter ((C.logarithm sign i i).domain_open ρ.representative)).inter
          (isOpen_iInter_of_finite fun c' =>
            ((s₂.coef c'.1).fn sign).domain_open (r2 c'.1 c'.2).representative))
      have hx₁ : x0 ∈ D₁ :=
        ⟨⟨hxU₁, ρ.contains⟩, Set.mem_iInter.mpr fun c' => (r1 c'.1 c'.2).contains⟩
      have hx₂ : x0 ∈ D₂ :=
        ⟨⟨hxU₂, ρ.contains⟩, Set.mem_iInter.mpr fun c' => (r2 c'.1 c'.2).contains⟩
      have hcd1 := remainder_contDiffOn hU₁ hg₁ ρ
        (f := fun t _ => (s₁.coef t).fn sign) (r := r1)
        (D := D₁) (fun y hy => hy.1.1) (fun y hy => hy.1.2)
        (fun t ht y hy => (Set.mem_iInter.mp hy.2) ⟨t, ht⟩)
      have hcd2 := remainder_contDiffOn hU₂ hg₂ ρ
        (f := fun t _ => (s₂.coef t).fn sign) (r := r2)
        (D := D₂) (fun y hy => hy.1.1) (fun y hy => hy.1.2)
        (fun t ht y hy => (Set.mem_iInter.mp hy.2) ⟨t, ht⟩)
      have hb1 : JetBound rem1 x0 N
          (K₁ * Real.exp (-(c0 - η) *
            (((A.test a).geometry.determination sign i).scale i z).re)) :=
        hA₁ a sign z hz hr₁ ρ r1
      have hb2 : JetBound rem2 x0 N
          (K₂ * Real.exp (-(c0 - η) *
            (((A.test a).geometry.determination sign i).scale i z).re)) :=
        hA₂ a sign z hz hr₂ ρ r2
      have hadd := jetBound_add_bound (hD₁o.inter hD₂o)
        (hcd1.mono Set.inter_subset_left) (hcd2.mono Set.inter_subset_right)
        ⟨hx₁, hx₂⟩ hb1 hb2
      exact JetBound.of_eventuallyEq hgoal.symm (JetBound.factor_add hadd)

end Hilbert16.OwningSymbols
