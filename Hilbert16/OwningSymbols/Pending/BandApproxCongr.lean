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
/-!
# Band approximations of equal germs and agreeing series

Source: 04-calculus.tex:101–109,245–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}

/- Proof sketch. `smooth`: intersect the open set of `g` with an open neighbourhood on which `g' = g`.
`reps`/`coef_growth` for `s'`: by the second half of `CoefAgree` every representative of a
coefficient of `s'` has the germ of one of `s`, so the jets at the point agree
(`complexIndependentJet_congr`); existence from the first half and `h.reps`. `approx`: the
terms below `c₀ ≤ c` coincide (first half), and the summands and `g'` have the same germs,
so the jets of the remainders agree.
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

/-- Equal germs at a point have the same jet bound there. -/
private theorem jetBound_of_eventuallyEq {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {N : ℕ} {B : ℝ} (hfg : f =ᶠ[nhds x] g) (hg : JetBound g x N B) :
    JetBound f x N B := by
  intro w hw
  rw [(Hilbert16.Blueprint.complexIndependentJet_eventuallyEq hfg w).self_of_nhds]
  exact hg w hw

/-- A finite sum respects germ equality of the summands. -/
private theorem eventuallyEq_sum_point {α X : Type} {s : Finset α} {f g : α → X → ℂ}
    {l : Filter X} (h : ∀ i ∈ s, f i =ᶠ[l] g i) :
    (fun y => ∑ i ∈ s, f i y) =ᶠ[l] fun y => ∑ i ∈ s, g i y := by
  refine Filter.Eventually.mono ((Finset.eventually_all s).mpr h) ?_
  intro y hy
  exact Finset.sum_congr rfl hy

open Classical in
/-- Summing a membership-dependent term over `s.attach` is the plain sum of that term. -/
private theorem attach_sum_eq_dite {α M : Type} [AddCommMonoid M] (s : Finset α)
    (f : (a : α) → a ∈ s → M) :
    (∑ x ∈ s.attach, f x.1 x.2) = ∑ a ∈ s, if h : a ∈ s then f a h else 0 := by
  have hcongr : (∑ x ∈ s.attach, f x.1 x.2) =
      ∑ x ∈ s.attach, (if h : x.1 ∈ s then f x.1 h else 0) := by
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [dite_eq_left x.2]
  rw [hcongr]
  exact Finset.sum_attach s (fun a => if h : a ∈ s then f a h else 0)

/-- A band approximation transfers to functions with the same germs and to a series
whose coefficients agree below the maximal cutoff. -/
theorem BandApprox.congr {g g' : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s s' : TailSeries C D i hi} {N : ℕ} {η c : ℝ} (h : BandApprox A E g s N η c)
    (hg : ∀ a sign z, z ∈ bandFringe A E a sign i →
      g' a sign z =ᶠ[nhds ((A.test a).input z)] g a sign z)
    (hs : s.CoefAgree s' c) :
    BandApprox A E g' s' N η c := by
  refine
    { smooth := ?_
      reps := ?_
      coef_growth := ?_
      approx := ?_ }
  · intro a sign z hz
    obtain ⟨U, hU, hxU, hcont⟩ := h.smooth a sign z hz
    obtain ⟨V, hV, hEq⟩ := (hg a sign z hz).exists_mem
    obtain ⟨O, hOV, hO, hxO⟩ := mem_nhds_iff.mp hV
    refine ⟨O ∩ U, hO.inter hU, ⟨hxO, hxU⟩, ?_⟩
    refine (hcont.mono Set.inter_subset_right).congr ?_
    intro y hy
    exact hEq (hOV hy.1)
  · intro c' hc' hlt a sign z hz
    have hmem : c' ∈ s.support := (hs.1 c' hlt).1 hc'
    obtain ⟨r⟩ := h.reps c' hmem hlt a sign z hz
    obtain ⟨r', _⟩ :=
      (hs.2 c' hmem hlt sign ((E a).lift sign ⟨i.val + 1, hi⟩) ((A.test a).input z)).1 r
    exact ⟨r'⟩
  · intro c' hc' hlt
    have hmem : c' ∈ s.support := (hs.1 c' hlt).1 hc'
    obtain ⟨G, H, hFam, hJ⟩ := h.coef_growth c' hmem hlt
    refine ⟨G, H, hFam, ?_⟩
    intro a sign z hz hready r'
    obtain ⟨r, hgerm⟩ :=
      (hs.2 c' hmem hlt sign ((E a).lift sign ⟨i.val + 1, hi⟩) ((A.test a).input z)).2 r'
    exact jetBound_of_eventuallyEq hgerm (hJ a sign z hz hready r)
  · intro c0 hc0
    classical
    obtain ⟨K, H, hFam, hAp⟩ := h.approx c0 hc0
    refine ⟨K, H, hFam, ?_⟩
    intro a sign z hz hready ρ r'
    let x : ComplexSpace (n + k) := (A.test a).input z
    let lift : Tag := (E a).lift sign ⟨i.val + 1, hi⟩
    have hterms : s'.terms c0 = s.terms c0 := by
      ext t
      rw [TailSeries.mem_terms, TailSeries.mem_terms]
      constructor
      · rintro ⟨hsup, hlt⟩
        exact ⟨(hs.1 t (hlt.trans_le hc0)).1 hsup, hlt⟩
      · rintro ⟨hsup, hlt⟩
        exact ⟨(hs.1 t (hlt.trans_le hc0)).2 hsup, hlt⟩
    let ht' : ∀ t, t ∈ s.terms c0 → t ∈ s'.terms c0 := fun t ht => by
      rw [hterms]
      exact ht
    have hmatch : ∀ t (ht : t ∈ s.terms c0),
        ∃ ρs : RepresentativeAt ((s.coef t).fn sign) lift x,
          ((s'.coef t).fn sign).value (r' t (ht' t ht)).representative =ᶠ[nhds x]
            ((s.coef t).fn sign).value ρs.representative := by
      intro t ht
      have hmem := (TailSeries.mem_terms s c0 t).1 ht
      exact (hs.2 t hmem.1 (hmem.2.trans_le hc0) sign lift x).2 (r' t (ht' t ht))
    let ρs : ∀ t, t ∈ s.terms c0 →
        RepresentativeAt ((s.coef t).fn sign) lift x :=
      fun t ht => (hmatch t ht).choose
    have hρs : ∀ t (ht : t ∈ s.terms c0),
        ((s'.coef t).fn sign).value (r' t (ht' t ht)).representative =ᶠ[nhds x]
          ((s.coef t).fn sign).value (ρs t ht).representative :=
      fun t ht => (hmatch t ht).choose_spec
    have hJ := hAp a sign z hz hready ρ ρs
    let sum' : ComplexSpace (n + k) → ℂ := fun y =>
      ∑ t ∈ s'.terms c0, if h : t ∈ s'.terms c0 then
        bandWeight ρ t y * ((s'.coef t).fn sign).value (r' t h).representative y else 0
    let sumS : ComplexSpace (n + k) → ℂ := fun y =>
      ∑ t ∈ s.terms c0, if h : t ∈ s.terms c0 then
        bandWeight ρ t y * ((s.coef t).fn sign).value (ρs t h).representative y else 0
    have hsum' : (fun y => ∑ c' ∈ (s'.terms c0).attach,
          bandWeight ρ c'.1 y *
            ((s'.coef c'.1).fn sign).value (r' c'.1 c'.2).representative y) = sum' := by
      funext y
      exact attach_sum_eq_dite (s'.terms c0) fun t h =>
        bandWeight ρ t y * ((s'.coef t).fn sign).value (r' t h).representative y
    have hsumS : (fun y => ∑ c' ∈ (s.terms c0).attach,
          bandWeight ρ c'.1 y *
            ((s.coef c'.1).fn sign).value (ρs c'.1 c'.2).representative y) = sumS := by
      funext y
      exact attach_sum_eq_dite (s.terms c0) fun t h =>
        bandWeight ρ t y * ((s.coef t).fn sign).value (ρs t h).representative y
    have hsumOnS : sum' =
        (fun y => ∑ t ∈ s.terms c0, if h : t ∈ s'.terms c0 then
          bandWeight ρ t y * ((s'.coef t).fn sign).value (r' t h).representative y else 0) := by
      funext y
      exact Finset.sum_congr hterms (fun _ _ => rfl)
    have hsumGerm : sum' =ᶠ[nhds x] sumS := by
      refine Filter.EventuallyEq.trans (Filter.EventuallyEq.of_eq hsumOnS) ?_
      refine eventuallyEq_sum_point ?_
      intro t ht
      have hprod :
          (fun y => bandWeight ρ t y *
              ((s'.coef t).fn sign).value (r' t (ht' t ht)).representative y) =ᶠ[nhds x]
            fun y => bandWeight ρ t y *
              ((s.coef t).fn sign).value (ρs t ht).representative y :=
        Filter.EventuallyEq.mul_left (f₃ := bandWeight ρ t) (hρs t ht)
      have hL : (fun y => if h : t ∈ s'.terms c0 then
            bandWeight ρ t y * ((s'.coef t).fn sign).value (r' t h).representative y else 0) =
          fun y => bandWeight ρ t y *
            ((s'.coef t).fn sign).value (r' t (ht' t ht)).representative y := by
        funext y
        rw [dite_eq_left (ht' t ht)]
      have hR : (fun y => if h : t ∈ s.terms c0 then
            bandWeight ρ t y * ((s.coef t).fn sign).value (ρs t h).representative y else 0) =
          fun y => bandWeight ρ t y *
            ((s.coef t).fn sign).value (ρs t ht).representative y := by
        funext y
        rw [dite_eq_left ht]
      exact (Filter.EventuallyEq.of_eq hL).trans (hprod.trans (Filter.EventuallyEq.of_eq hR).symm)
    have hrem :
        (fun y => g' a sign z y - ∑ c' ∈ (s'.terms c0).attach,
            bandWeight ρ c'.1 y *
              ((s'.coef c'.1).fn sign).value (r' c'.1 c'.2).representative y) =ᶠ[nhds x]
          fun y => g a sign z y - ∑ c' ∈ (s.terms c0).attach,
            bandWeight ρ c'.1 y *
              ((s.coef c'.1).fn sign).value (ρs c'.1 c'.2).representative y := by
      have hsub := (hg a sign z hz).sub (Filter.EventuallyEq.trans (Filter.EventuallyEq.of_eq hsum')
        (hsumGerm.trans (Filter.EventuallyEq.of_eq hsumS).symm))
      have hL :
          (fun y => g' a sign z y - ∑ c' ∈ (s'.terms c0).attach,
              bandWeight ρ c'.1 y *
                ((s'.coef c'.1).fn sign).value (r' c'.1 c'.2).representative y) =
            g' a sign z - fun y => ∑ c' ∈ (s'.terms c0).attach,
              bandWeight ρ c'.1 y *
                ((s'.coef c'.1).fn sign).value (r' c'.1 c'.2).representative y := by
        funext y
        rw [Pi.sub_apply]
      have hR :
          (fun y => g a sign z y - ∑ c' ∈ (s.terms c0).attach,
              bandWeight ρ c'.1 y *
                ((s.coef c'.1).fn sign).value (ρs c'.1 c'.2).representative y) =
            g a sign z - fun y => ∑ c' ∈ (s.terms c0).attach,
              bandWeight ρ c'.1 y *
                ((s.coef c'.1).fn sign).value (ρs c'.1 c'.2).representative y := by
        funext y
        rw [Pi.sub_apply]
      exact (Filter.EventuallyEq.of_eq hL).trans (hsub.trans (Filter.EventuallyEq.of_eq hR).symm)
    exact jetBound_of_eventuallyEq hrem hJ

end Hilbert16.OwningSymbols
