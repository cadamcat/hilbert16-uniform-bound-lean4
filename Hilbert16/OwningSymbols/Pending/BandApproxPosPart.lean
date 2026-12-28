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
/-!
# The part of positive order of a band approximation

Source: 04-calculus.tex:315–354.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}

private theorem scale_re_positive {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j l : Fin m} {z : ℂ} (hjl : j ≤ l)
    (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale l z).re := by
  have href := G.reference_positive sign j l z.re hz.1
  have hpositive : 0 < P.scale l z.re / (1 + P.referenceLog l z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact hpositive.trans_le (G.retained_buffer sign j l z hjl hz)

private theorem posPart_support (s : TailSeries C D i hi) :
    s.posPart.support = s.support \ {0} := rfl

private theorem posPart_coef_of_ne (s : TailSeries C D i hi) {a : ℝ} (ha : a ≠ 0) :
    s.posPart.coef a = s.coef a := by
  classical
  unfold TailSeries.posPart
  dsimp
  split_ifs with h
  · exact absurd h ha
  · rfl

private theorem posPart_coef_fn_of_ne (s : TailSeries C D i hi) {a : ℝ} (ha : a ≠ 0)
    (sign : Bool) :
    ((s.posPart.coef a).fn sign) = ((s.coef a).fn sign) :=
  congrArg (fun t => t.fn sign) (posPart_coef_of_ne s ha)

private theorem posPart_terms_filter (s : TailSeries C D i hi) (c₀ : ℝ) :
    s.posPart.terms c₀ = (s.terms c₀).filter (fun a => a ≠ 0) := by
  classical
  ext a
  simp only [Finset.mem_filter, TailSeries.mem_terms, posPart_support, Set.mem_diff,
    Set.mem_singleton_iff, ne_eq]
  tauto

private theorem cast_rep_value {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g)
    {t : Tag} {x : ComplexSpace d} (r : RepresentativeAt f t x) (y : ComplexSpace d) :
    g.value (h ▸ r).representative y = f.value r.representative y := by
  subst h
  rfl

private theorem bandWeight_zero {sign : Bool} {lift : Tag} {x : ComplexSpace (n + k)}
    (ρ : RepresentativeAt (C.logarithm sign i i) lift x) :
    bandWeight ρ (0 : ℝ) = fun _ => (1 : ℂ) := by
  funext y
  unfold bandWeight
  simp [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]

private theorem sum_attach_as {α M : Type} [AddCommMonoid M] (s : Finset α)
    (f : {x // x ∈ s} → M) (g : α → M) (h : ∀ x : {x // x ∈ s}, f x = g x.1) :
    ∑ x ∈ s.attach, f x = ∑ a ∈ s, g a := by
  have hleft : ∑ x ∈ s.attach, f x = ∑ x ∈ s.attach, g (x : α) :=
    Finset.sum_congr rfl fun x _ => h x
  rw [hleft]
  exact Finset.sum_attach s g

private theorem terms_sum_zero_of_nonpos (s : TailSeries C D i hi) {c₀ : ℝ} (hc₀ : c₀ ≤ 0)
    {M : Type} [AddCommMonoid M] (f : {x // x ∈ s.terms c₀} → M) :
    ∑ x ∈ (s.terms c₀).attach, f x = 0 := by
  refine Finset.sum_eq_zero ?_
  intro x hx
  exfalso
  have hmem := (TailSeries.mem_terms s c₀ x.1).mp x.2
  have hnn := s.nonneg x.1 hmem.1
  linarith

/-- Jets are unchanged when the functions agree on a neighborhood of the point. -/
private theorem JetBound.of_eventuallyEq {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {N : ℕ} {B : ℝ} (h : f =ᶠ[nhds x] g) (hg : JetBound g x N B) :
    JetBound f x N B := by
  intro w hw
  have heq : complexIndependentJet w f x = complexIndependentJet w g x :=
    (Hilbert16.Blueprint.complexIndependentJet_eventuallyEq h w).self_of_nhds
  rw [heq]
  exact hg w hw

private theorem catThreshold_family {H₁ H₂ : RateThreshold m}
    (h₁ : FamilyThreshold A H₁) (h₂ : FamilyThreshold A H₂) :
    FamilyThreshold A ⟨H₁.comparisons ++ H₂.comparisons⟩ := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h₁ e he
  · exact h₂ e he

private theorem catThreshold_ready_left {H₁ H₂ : RateThreshold m} {P : FreePath F} {u : ℝ}
    (hr : RateThreshold.Ready ⟨H₁.comparisons ++ H₂.comparisons⟩ P u) : H₁.Ready P u :=
  fun e he => hr e (List.mem_append_left _ he)

private theorem catThreshold_ready_right {H₁ H₂ : RateThreshold m} {P : FreePath F} {u : ℝ}
    (hr : RateThreshold.Ready ⟨H₁.comparisons ++ H₂.comparisons⟩ P u) : H₂.Ready P u :=
  fun e he => hr e (List.mem_append_right _ he)

private theorem bandWeight_zero_apply {sign : Bool} {lift : Tag} {x : ComplexSpace (n + k)}
    (ρ : RepresentativeAt (C.logarithm sign i i) lift x) (y : ComplexSpace (n + k)) :
    bandWeight ρ (0 : ℝ) y = 1 :=
  congrFun (bandWeight_zero ρ) y

private theorem zero_rep_value_eq (s : TailSeries C D i hi) {sign : Bool}
    {t : Tag} {x : ComplexSpace (n + k)}
    (r0 : RepresentativeAt ((s.coef (0 : ℝ)).fn sign) t x) (h0 : (0 : ℝ) = 0)
    (y : ComplexSpace (n + k)) :
    ((s.coef (0 : ℝ)).fn sign).value
        ((congrArg (fun b : ℝ => ((s.coef b).fn sign)) h0.symm ▸ r0).representative) y =
      ((s.coef (0 : ℝ)).fn sign).value r0.representative y := by
  cases h0
  rfl

private theorem posPart_rep_value_eq (s : TailSeries C D i hi) {c₀ : ℝ} {sign : Bool}
    {t : Tag} {x : ComplexSpace (n + k)}
    (r : ∀ c' ∈ s.posPart.terms c₀,
      RepresentativeAt ((s.posPart.coef c').fn sign) t x)
    {c' : ℝ} (hne0 : c' ≠ 0) (hP : c' ∈ s.posPart.terms c₀) (y : ComplexSpace (n + k)) :
    ((s.coef c').fn sign).value
        ((posPart_coef_fn_of_ne s hne0 sign ▸ r c' hP).representative) y =
      ((s.posPart.coef c').fn sign).value (r c' hP).representative y :=
  cast_rep_value (posPart_coef_fn_of_ne s hne0 sign) (r c' hP) y

/- Proof sketch. `s.posPart` has support `s.support \ {0}` and the same coefficients off `0`. The subtracted
function is the coefficient at `0` on its chosen representative (it exists: from `reps` if
`0 ∈ s.support`, from `RepComplete` otherwise, and then it vanishes near the point), smooth
near the point. Since `W^0 = 1`, for a cutoff `c₀ > 0` the remainder of `g - c_0` after
`terms s.posPart c₀ = terms s c₀ \ {0}` equals the remainder of `g` after `terms s c₀`;
for `c₀ ≤ 0` bound `g` and `c_0` by their growth `e^{η Y}` (the `approx` of `g` at `c₀`,
`coef_growth` at `0`).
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
/-- Removing the coefficient of order zero from a band approximation approximates the
part of positive order. -/
theorem BandApprox.posPart {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η c : ℝ} (h : BandApprox A E g s N η c)
    (hs : s.RepComplete) (hc : 0 < c) :
    BandApprox A E (fun a sign z y => g a sign z y -
        repValue ((s.coef 0).fn sign) ((E a).lift sign ⟨i.val + 1, hi⟩) ((A.test a).input z) y)
      s.posPart N η c := by
  classical
  refine ⟨?smooth, ?reps, ?coef_growth, ?approx⟩
  · intro a sign z hz
    obtain ⟨U, hU, hxU, hg⟩ := h.smooth a sign z hz
    have hne : Nonempty (RepresentativeAt ((s.coef 0).fn sign)
        ((E a).lift sign ⟨i.val + 1, hi⟩) ((A.test a).input z)) := by
      by_cases h0 : (0 : ℝ) ∈ s.support
      · exact h.reps 0 h0 hc a sign z hz
      · exact hs 0 h0 sign _ _
    let r0 := hne.some
    let dom := ((s.coef 0).fn sign).domain r0.representative
    refine ⟨U ∩ dom, hU.inter (((s.coef 0).fn sign).domain_open _), ⟨hxU, r0.contains⟩, ?_⟩
    have hsub : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => g a sign z y -
        ((s.coef 0).fn sign).value hne.some.representative y) (U ∩ dom) :=
      (hg.mono Set.inter_subset_left).sub
        ((((s.coef 0).fn sign).smooth hne.some.representative).mono Set.inter_subset_right)
    rw [repValue, dite_eq_left hne]
    exact hsub
  · intro c' hc' hlt a sign z hz
    have hsup : c' ∈ s.support ∧ c' ≠ 0 := by
      rw [posPart_support] at hc'
      simpa [Set.mem_diff, Set.mem_singleton_iff] using hc'
    rw [posPart_coef_fn_of_ne s hsup.2]
    exact h.reps c' hsup.1 hlt a sign z hz
  · intro c' hc' hlt
    have hsup : c' ∈ s.support ∧ c' ≠ 0 := by
      rw [posPart_support] at hc'
      simpa [Set.mem_diff, Set.mem_singleton_iff] using hc'
    rw [posPart_coef_of_ne s hsup.2]
    exact h.coef_growth c' hsup.1 hlt
  · intro c₀ hc₀
    by_cases h0s : (0 : ℝ) ∈ s.support
    · by_cases hterms0 : (0 : ℝ) ∈ s.terms c₀
      · obtain ⟨K, Hθ, hHθ, hA⟩ := h.approx c₀ hc₀
        refine ⟨K, Hθ, hHθ, ?_⟩
        intro a sign z hz hr ρ r
        have h0mem := (TailSeries.mem_terms s c₀ (0 : ℝ)).mp hterms0
        have hne : Nonempty (RepresentativeAt ((s.coef 0).fn sign)
            ((E a).lift sign ⟨i.val + 1, hi⟩) ((A.test a).input z)) :=
          h.reps 0 h0mem.1 hc a sign z hz
        let r0 := hne.some
        let x := (A.test a).input z
        let t := (E a).lift sign ⟨i.val + 1, hi⟩
        let rFull : ∀ c' ∈ s.terms c₀,
            RepresentativeAt ((s.coef c').fn sign) t x :=
          fun c' hc' => if h0 : c' = 0 then
            (congrArg (fun b : ℝ => ((s.coef b).fn sign)) h0.symm) ▸ r0
          else
            posPart_coef_fn_of_ne s h0 sign ▸
              r c' (by rw [posPart_terms_filter]; exact Finset.mem_filter.mpr ⟨hc', h0⟩)
        have hJA := hA a sign z hz hr ρ rFull
        have hfun :
            (fun y => g a sign z y - repValue ((s.coef 0).fn sign) t x y -
                ∑ c' ∈ (s.posPart.terms c₀).attach, bandWeight ρ c'.1 y *
                  ((s.posPart.coef c'.1).fn sign).value (r c'.1 c'.2).representative y) =
            (fun y => g a sign z y -
                ∑ c' ∈ (s.terms c₀).attach, bandWeight ρ c'.1 y *
                  ((s.coef c'.1).fn sign).value (rFull c'.1 c'.2).representative y) := by
          funext y
          let sumFull : ℂ := ∑ c' ∈ (s.terms c₀).attach, bandWeight ρ c'.1 y *
            ((s.coef c'.1).fn sign).value (rFull c'.1 c'.2).representative y
          let sumPos : ℂ := ∑ c' ∈ (s.posPart.terms c₀).attach, bandWeight ρ c'.1 y *
            ((s.posPart.coef c'.1).fn sign).value (r c'.1 c'.2).representative y
          let φ : ℝ → ℂ := fun b =>
            if hb : b ∈ s.terms c₀ then
              bandWeight ρ b y * ((s.coef b).fn sign).value (rFull b hb).representative y
            else 0
          have hFull : sumFull = ∑ b ∈ s.terms c₀, φ b :=
            sum_attach_as (s.terms c₀) _ φ fun c' => by
              dsimp only [φ]
              rw [dif_pos c'.2]
          have hPos : sumPos = ∑ b ∈ s.posPart.terms c₀, φ b :=
            sum_attach_as (s.posPart.terms c₀) _ φ fun c' => by
              have hfilt : c'.1 ∈ (s.terms c₀).filter (fun a => a ≠ 0) := by
                simpa [posPart_terms_filter] using c'.2
              have hS : c'.1 ∈ s.terms c₀ := (Finset.mem_filter.mp hfilt).1
              have hne0 : c'.1 ≠ 0 := (Finset.mem_filter.mp hfilt).2
              dsimp only [φ]
              rw [dif_pos hS]
              dsimp only [rFull]
              rw [dif_neg hne0]
              have hval := posPart_rep_value_eq s r hne0 c'.2 y
              congr 1
              exact hval.symm
          have hsplit : ∑ b ∈ s.terms c₀, φ b = φ 0 + ∑ b ∈ s.posPart.terms c₀, φ b := by
            have hPeq : s.posPart.terms c₀ = (s.terms c₀).erase 0 := by
              rw [posPart_terms_filter, Finset.filter_ne']
            rw [hPeq]
            exact (Finset.add_sum_erase (s.terms c₀) φ hterms0).symm
          have hφ0 : φ 0 = repValue ((s.coef 0).fn sign) t x y := by
            dsimp only [φ]
            rw [dif_pos hterms0]
            rw [bandWeight_zero_apply ρ y, one_mul]
            dsimp only [rFull]
            rw [dif_pos (rfl : (0 : ℝ) = 0)]
            rw [zero_rep_value_eq s r0 rfl y]
            rw [repValue, dite_eq_left hne]
          have hsum : sumFull = repValue ((s.coef 0).fn sign) t x y + sumPos := by
            rw [hFull, hsplit, hφ0, hPos]
          calc
            g a sign z y - repValue ((s.coef 0).fn sign) t x y - sumPos =
                g a sign z y - (repValue ((s.coef 0).fn sign) t x y + sumPos) :=
              sub_sub _ _ _
            _ = g a sign z y - sumFull := by rw [hsum]
        intro w hw
        rw [hfun]
        exact hJA w hw
      · have hc₀le : c₀ ≤ 0 := by
          by_contra hlt
          exact hterms0 ((TailSeries.mem_terms s c₀ (0 : ℝ)).mpr ⟨h0s, not_le.mp hlt⟩)
        obtain ⟨K, Ha, hHa, hA⟩ := h.approx c₀ hc₀
        obtain ⟨G, Hg, hHg, hG⟩ := h.coef_growth 0 h0s hc
        refine ⟨K + G, ⟨Ha.comparisons ++ Hg.comparisons⟩, catThreshold_family hHa hHg, ?_⟩
        intro a sign z hz hr ρ r
        have hrA := catThreshold_ready_left (H₁ := Ha) (H₂ := Hg) hr
        have hrG := catThreshold_ready_right (H₁ := Ha) (H₂ := Hg) hr
        have hne : Nonempty (RepresentativeAt ((s.coef 0).fn sign)
            ((E a).lift sign ⟨i.val + 1, hi⟩) ((A.test a).input z)) :=
          h.reps 0 h0s hc a sign z hz
        let r0 := hne.some
        let x := (A.test a).input z
        set Y := (((A.test a).geometry.determination sign i).scale i z).re with hYdef
        have hYpos : 0 < Y := by
          rw [hYdef]
          exact scale_re_positive (A.test a).geometry (j := i) (l := i) le_rfl hz.1.1
        have rFull : ∀ c' ∈ s.terms c₀, RepresentativeAt ((s.coef c').fn sign)
            ((E a).lift sign ⟨i.val + 1, hi⟩) x := by
          intro c' hc'
          exfalso
          have hmem := (TailSeries.mem_terms s c₀ c').mp hc'
          have hnn := s.nonneg c' hmem.1
          linarith
        have hJA := hA a sign z hz hrA ρ rFull
        have hsumFull : ∀ y, (∑ c' ∈ (s.terms c₀).attach, bandWeight ρ c'.1 y *
            ((s.coef c'.1).fn sign).value (rFull c'.1 c'.2).representative y) = 0 :=
          fun _ => terms_sum_zero_of_nonpos s hc₀le _
        have hsumPos : ∀ y, (∑ c' ∈ (s.posPart.terms c₀).attach, bandWeight ρ c'.1 y *
            ((s.posPart.coef c'.1).fn sign).value (r c'.1 c'.2).representative y) = 0 :=
          fun _ => terms_sum_zero_of_nonpos s.posPart hc₀le _
        have hJg : JetBound (g a sign z) x N (K * Real.exp (-(c₀ - η) * Y)) := by
          intro w hw
          have hraw := hJA w hw
          have hf : (fun y => g a sign z y - ∑ c' ∈ (s.terms c₀).attach,
              bandWeight ρ c'.1 y *
                ((s.coef c'.1).fn sign).value (rFull c'.1 c'.2).representative y) =
              g a sign z := by
            funext y
            rw [hsumFull y, sub_zero]
          rw [hf, ← hYdef] at hraw
          exact hraw
        have hJG : JetBound (((s.coef 0).fn sign).value r0.representative) x N
            (G * Real.exp (η * Y)) := by
          have hraw := hG a sign z hz hrG r0
          rw [← hYdef] at hraw
          exact hraw
        have hG0 : 0 ≤ G :=
          nonneg_of_mul_nonneg_left hJG.nonneg (Real.exp_pos _)
        have hexp : Real.exp (η * Y) ≤ Real.exp (-(c₀ - η) * Y) := by
          refine Real.exp_le_exp.mpr ?_
          have hrest : 0 ≤ (-c₀) * Y := mul_nonneg (neg_nonneg.mpr hc₀le) hYpos.le
          have hlin : -(c₀ - η) * Y = η * Y + (-c₀) * Y := by
            calc
              -(c₀ - η) * Y = (η - c₀) * Y := by rw [neg_sub]
              _ = (η + -c₀) * Y := by rw [sub_eq_add_neg]
              _ = η * Y + (-c₀) * Y := by rw [add_mul]
          rw [hlin]
          exact le_add_of_nonneg_right hrest
        have hrep : ∀ y, repValue ((s.coef 0).fn sign)
            ((E a).lift sign ⟨i.val + 1, hi⟩) x y =
            ((s.coef 0).fn sign).value r0.representative y := by
          intro y
          rw [repValue, dite_eq_left hne]
        have htarget : (fun y => g a sign z y - repValue ((s.coef 0).fn sign)
              ((E a).lift sign ⟨i.val + 1, hi⟩) x y -
              ∑ c' ∈ (s.posPart.terms c₀).attach, bandWeight ρ c'.1 y *
                ((s.posPart.coef c'.1).fn sign).value (r c'.1 c'.2).representative y) =
            (fun y => g a sign z y - ((s.coef 0).fn sign).value r0.representative y) := by
          funext y
          rw [hsumPos y, sub_zero, hrep y]
        obtain ⟨U, hU, hxU, hgU⟩ := h.smooth a sign z hz
        let dom := ((s.coef 0).fn sign).domain r0.representative
        have hop : IsOpen (U ∩ dom) :=
          hU.inter (((s.coef 0).fn sign).domain_open r0.representative)
        have hx : x ∈ U ∩ dom := ⟨hxU, r0.contains⟩
        have hgC : ContDiffOn ℝ (⊤ : ℕ∞) (g a sign z) (U ∩ dom) :=
          hgU.mono Set.inter_subset_left
        have hcC : ContDiffOn ℝ (⊤ : ℕ∞)
            (((s.coef 0).fn sign).value r0.representative) (U ∩ dom) :=
          (((s.coef 0).fn sign).smooth r0.representative).mono Set.inter_subset_right
        intro w hw
        rw [htarget]
        rw [independentJet_sub hop hgC hcC w hx]
        calc
          ‖complexIndependentJet w (g a sign z) x -
              complexIndependentJet w (((s.coef 0).fn sign).value r0.representative) x‖
            ≤ ‖complexIndependentJet w (g a sign z) x‖ +
              ‖complexIndependentJet w (((s.coef 0).fn sign).value r0.representative) x‖ :=
              norm_sub_le _ _
          _ ≤ K * Real.exp (-(c₀ - η) * Y) + G * Real.exp (η * Y) :=
              add_le_add (hJg w hw) (hJG w hw)
          _ ≤ K * Real.exp (-(c₀ - η) * Y) + G * Real.exp (-(c₀ - η) * Y) :=
              add_le_add_right (mul_le_mul_of_nonneg_left hexp hG0)
                (K * Real.exp (-(c₀ - η) * Y))
          _ = (K + G) * Real.exp (-(c₀ - η) * Y) := by rw [← add_mul]
    · obtain ⟨K, Hθ, hHθ, hA⟩ := h.approx c₀ hc₀
      refine ⟨K, Hθ, hHθ, ?_⟩
      intro a sign z hz hr ρ r
      let x := (A.test a).input z
      let t := (E a).lift sign ⟨i.val + 1, hi⟩
      have hne : Nonempty (RepresentativeAt ((s.coef 0).fn sign) t x) :=
        hs 0 h0s sign t x
      let r0 := hne.some
      have h0notT : (0 : ℝ) ∉ s.terms c₀ := by
        intro hmem
        exact h0s ((TailSeries.mem_terms s c₀ (0 : ℝ)).mp hmem).1
      have hPS : s.posPart.terms c₀ = s.terms c₀ := by
        rw [posPart_terms_filter]
        refine Finset.filter_eq_self.mpr ?_
        intro b hb hb0
        exact h0notT (hb0 ▸ hb)
      let rFull : ∀ c' ∈ s.terms c₀,
          RepresentativeAt ((s.coef c').fn sign) t x :=
        fun c' hc' =>
          posPart_coef_fn_of_ne s (by intro h0; exact h0notT (h0 ▸ hc')) sign ▸
            r c' (hPS.symm ▸ hc')
      have hJA := hA a sign z hz hr ρ rFull
      have hsums : ∀ y,
          (∑ c' ∈ (s.posPart.terms c₀).attach, bandWeight ρ c'.1 y *
              ((s.posPart.coef c'.1).fn sign).value (r c'.1 c'.2).representative y) =
          (∑ c' ∈ (s.terms c₀).attach, bandWeight ρ c'.1 y *
              ((s.coef c'.1).fn sign).value (rFull c'.1 c'.2).representative y) := by
        intro y
        let φ : ℝ → ℂ := fun b =>
          if hb : b ∈ s.terms c₀ then
            bandWeight ρ b y * ((s.coef b).fn sign).value (rFull b hb).representative y
          else 0
        let ψ : ℝ → ℂ := fun b =>
          if hb : b ∈ s.posPart.terms c₀ then
            bandWeight ρ b y *
              ((s.posPart.coef b).fn sign).value (r b hb).representative y
          else 0
        have hFull := sum_attach_as (s.terms c₀)
          (fun c' => bandWeight ρ c'.1 y *
            ((s.coef c'.1).fn sign).value (rFull c'.1 c'.2).representative y)
          φ fun c' => by
            dsimp only [φ]
            rw [dif_pos c'.2]
        have hPos := sum_attach_as (s.posPart.terms c₀)
          (fun c' => bandWeight ρ c'.1 y *
            ((s.posPart.coef c'.1).fn sign).value (r c'.1 c'.2).representative y)
          ψ fun c' => by
            dsimp only [ψ]
            rw [dif_pos c'.2]
        rw [hPos, hFull, hPS]
        refine Finset.sum_congr rfl ?_
        intro b hb
        dsimp only [ψ, φ]
        have hbP : b ∈ s.posPart.terms c₀ := hPS.symm ▸ hb
        rw [dif_pos hbP, dif_pos hb]
        congr 1
        dsimp only [rFull]
        exact (cast_rep_value
          (posPart_coef_fn_of_ne s (by intro h0; exact h0notT (h0 ▸ hb)) sign)
          (r b (hPS.symm ▸ hb)) y).symm
      have hrep : (fun y => repValue ((s.coef 0).fn sign) t x y) =ᶠ[nhds x]
          fun _ => (0 : ℂ) := by
        filter_upwards [(((s.coef 0).fn sign).domain_open r0.representative).mem_nhds
            r0.contains] with y hy
        have hv := s.absent_value 0 h0s sign r0.representative y hy
        simp [repValue, dif_pos hne, r0, hv]
      have hfun : (fun y => g a sign z y - repValue ((s.coef 0).fn sign) t x y -
          ∑ c' ∈ (s.posPart.terms c₀).attach, bandWeight ρ c'.1 y *
            ((s.posPart.coef c'.1).fn sign).value (r c'.1 c'.2).representative y) =ᶠ[nhds x]
          (fun y => g a sign z y -
            ∑ c' ∈ (s.terms c₀).attach, bandWeight ρ c'.1 y *
              ((s.coef c'.1).fn sign).value (rFull c'.1 c'.2).representative y) := by
        filter_upwards [hrep] with y hy
        rw [hsums y, hy, sub_zero]
      exact JetBound.of_eventuallyEq hfun hJA

end Hilbert16.OwningSymbols
