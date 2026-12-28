import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundBound
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPointGrowth
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.ExpLinear
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.ScaleModulus
import Hilbert16.ExponentialMonomial.TaylorGrowth
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.Separation.CollarDefects
/-!
# Growth of the displayed raws on a controlled family

On a controlled base family, past a threshold of the family's own
comparisons, every later scale has modulus at most `exp (Re Z_j + 1)`, every
background is at most `Re Z_j`, and the later scales have real parts at most
`Re Z_j`, below the side of band `j`. So a displayed raw whose base factors
and backgrounds have logarithmic jets at most `G` has logarithmic jets at most
`a (G + Re Z_j + 1)`, with `a` depending only on the label's terms and the
word length.
Source: 03-separation.tex:93–100,115–118; 04-calculus.tex:101–109,288–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Entering collars of a band lie below its side. -/
theorem entering_collar_belowSide {P : FreePath F} (G : AngularGeometry P) {sign : Bool}
    {j : Fin m} (h : 0 < j.val) {z : ℂ}
    (hzc : z ∈ (G.room sign ⟨j.val - 1, by omega⟩).collar) (hzd : z ∈ (G.room sign j).domain) :
    z ∈ (G.room sign j).belowSide := by
  have hj : (j.val - 1) + 1 < m := by omega
  have hside := (Hilbert16.Separation.collar_inward_next G (j := ⟨j.val - 1, by omega⟩) hj hzc).2.2
  have he : (⟨(j.val - 1) + 1, hj⟩ : Fin m) = j := Fin.ext (by simp only; omega)
  rw [he] at hside
  exact ⟨hzd, hside.le⟩

/-- Below the side, the later scales have real parts at most the own one. -/
theorem belowSide_later_re_le {P : FreePath F} (G : AngularGeometry P) {sign : Bool}
    {j l : Fin m} (hjl : j ≤ l) {z : ℂ} (hz : z ∈ (G.room sign j).belowSide) :
    |((G.determination sign j).scale l z).re| ≤ ((G.determination sign j).scale j z).re := by
  have hdom := hz.1
  rw [abs_of_pos (G.scale_re_positive hjl hdom)]
  rcases hjl.lt_or_eq with hlt | rfl
  · have hbuf := G.inward_buffer sign j z hdom hz.2
    have hsum : ((G.determination sign j).scale l z).re ≤
        ∑ i ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale i z).re :=
      Finset.single_le_sum (f := fun i => ((G.determination sign j).scale i z).re)
        (fun i hi => (G.scale_re_positive (le_of_lt (Finset.mem_filter.mp hi).2) hdom).le)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    have hsum0 : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale i z).re :=
      Finset.sum_nonneg fun i hi =>
        (G.scale_re_positive (le_of_lt (Finset.mem_filter.mp hi).2) hdom).le
    have hrest : 0 ≤ P.scale j z.re /
        (G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1)) := by
      have hf1 := G.reference_positive sign j j z.re hdom.1
      have := Real.rpow_pos_of_pos (lt_trans zero_lt_one hf1) (G.sidePower + 1)
      have := G.constant_positive
      exact div_nonneg (Real.exp_pos _).le (by positivity)
    have hW := G.sideWeight_large
    nlinarith
  · exact le_rfl

section

variable {R : PacketRequest m n k b} {ι : Type}

/-- The size of the family's reference logarithms past which its constants are
absorbed. -/
def growthLogStart (A : ControlledPacketTests F b R ι) : ℝ :=
  5040 * A.commonBound + A.commonBound ^ 2 + (R.taylorOrder + 2) * A.commonBound + 1

/-- The comparisons of displayed growth: the scale moduli and every reference
logarithm past the growth start. -/
def displayedGrowthThreshold (A : ControlledPacketTests F b R ι) : RateThreshold m :=
  ⟨(scaleModulusThreshold A).comparisons ++
    (List.finRange m).map fun j => (RateExpression.logarithm j, growthLogStart A)⟩

theorem displayedGrowthThreshold_expressions (A : ControlledPacketTests F b R ι) :
    ∀ e ∈ (displayedGrowthThreshold A).comparisons,
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact scaleModulusThreshold_expressions A e he
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons j
    exact ⟨t, ht, hte.symm⟩

theorem displayedGrowthThreshold_scale {A : ControlledPacketTests F b R ι} {i : ι} {u : ℝ}
    (hr : (displayedGrowthThreshold A).Ready (A.test i).path u) :
    (scaleModulusThreshold A).Ready (A.test i).path u :=
  fun e he => hr e (List.mem_append_left _ he)

theorem displayedGrowthThreshold_log {A : ControlledPacketTests F b R ι} {i : ι} {u : ℝ}
    (hr : (displayedGrowthThreshold A).Ready (A.test i).path u) (j : Fin m) :
    growthLogStart A ≤ (A.test i).path.referenceLog j u :=
  hr _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))

/-- Past the growth threshold below the side: the reference logarithm is at
most the real part of the scale, which is at least one, the backgrounds are
at most it, and the later scales have modulus at most `exp (Re Z_j + 1)`. -/
theorem displayedGrowth_point (A : ControlledPacketTests F b R ι) (i : ι) {sign : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).belowSide)
    (hr : (displayedGrowthThreshold A).Ready (A.test i).path z.re) :
    1 ≤ (((A.test i).geometry.determination sign j).scale j z).re ∧
    (∀ l, ‖((A.test i).geometry.determination sign j).background z l‖ ≤
      (((A.test i).geometry.determination sign j).scale j z).re) ∧
    (∀ l, j ≤ l → ‖((A.test i).geometry.determination sign j).scale l z‖ ≤
      Real.exp ((((A.test i).geometry.determination sign j).scale j z).re + 1)) := by
  have hc := A.geometry_bound i
  have hc0 := A.commonBound_positive
  have hlog := displayedGrowthThreshold_log hr j
  unfold growthLogStart at hlog
  have hN : (0 : ℝ) ≤ (R.taylorOrder + 2) * A.commonBound := by positivity
  have hsq : 0 ≤ A.commonBound ^ 2 := sq_nonneg _
  have hρ := belowSide_reference_le_scale (A.test i).geometry hz hc (by nlinarith)
  have hv := room_im_le_one (A.test i).geometry hz.1 hc (by nlinarith)
  refine ⟨by linarith, fun l => ?_, fun l hl => ?_⟩
  · refine (norm_band_background_le A i sign j l hz.1 hv).trans ?_
    linarith
  · refine (scaleModulus_norm_le A i hl hz.1 ((A.test i).cut_le_re_of_mem_room hz.1)
      (displayedGrowthThreshold_scale hr)).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)

end

section

variable (F) (C : PacketCore Tag F n b) (γ : Space m)
  (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))

variable {R Q : PacketRequest m n k b}
  (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
  {ι : Type} (A : ControlledPacketTests F b Q ι) (E : ∀ i, PacketEvaluation C (A.test i))

/-- Logarithmic growth of a displayed raw from logarithmic growth `G` of its
base factors and current backgrounds along the sublists of the word. -/
theorem displayedRaw_logPlusNorm_le (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (w : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).belowSide)
    (hr : (displayedGrowthThreshold A).Ready (A.test i).path z.re) {G : ℝ} (hG : 0 ≤ G)
    (hfac : ∀ f ∈ termFactors (displayedTerms C γ sign j α), ∀ v, v.Sublist w →
      logPlusNorm (((E i).backgroundRaw f.1 sign ⟨j.castSucc, f.2⟩).jet v z) ≤ G)
    (hbg : ∀ l v, v.Sublist w →
      logPlusNorm (((E i).backgroundRaw l sign ⟨j.castSucc, 0⟩).jet v z) ≤ G) :
    logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep hRQ (E i)).raw sign
      ⟨j.castSucc, α⟩).jet w z) ≤
      displayedTermConst F C γ sign j α w.length *
        (G + (((A.test i).geometry.determination sign j).scale j z).re + 1) := by
  obtain ⟨hone, hbgv, hscale⟩ := displayedGrowth_point A i hz hr
  have hY : 0 ≤ (((A.test i).geometry.determination sign j).scale j z).re := by linarith
  have hb := displayedRaw_jet_le F C γ scaleCoeff scaleRep hRQ (E i) sign j α hz.1 w hG hY
    (fun f hf v hv => norm_le_exp_of_logPlusNorm (hfac f hf v hv))
    (fun l v hv => by
      rw [← (E i).background_zero_value l sign j v z hz.1]
      exact norm_le_exp_of_logPlusNorm (hbg l v hv))
    hscale (fun _ _ l _ => (Complex.re_le_norm _).trans (hbgv l))
    (fun l hl => belowSide_later_re_le (A.test i).geometry hl hz)
  have ha := displayedTermConst_nonneg F C γ sign j α w.length
  have hle := hb.trans (taylorGrowthBound_le_displayedTermConst F C γ sign j α w.length hG hY)
  unfold logPlusNorm
  have h1 : max 1 ‖((displayedEvaluationOfBase F C γ scaleCoeff scaleRep hRQ (E i)).raw sign
      ⟨j.castSucc, α⟩).jet w z‖ ≤ Real.exp (displayedTermConst F C γ sign j α w.length *
        (G + (((A.test i).geometry.determination sign j).scale j z).re + 1)) :=
    max_le (Real.one_le_exp (mul_nonneg ha (by linarith))) hle
  calc _ ≤ Real.log (Real.exp (displayedTermConst F C γ sign j α w.length *
        (G + (((A.test i).geometry.determination sign j).scale j z).re + 1))) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h1
    _ = _ := Real.log_exp _

end

end Hilbert16.ExponentialMonomial

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The factors of the displayed terms are factors of the label's Taylor terms. -/
theorem mem_termFactors_labelTerms {C : PacketCore Tag F n b} {γ : Space m} {sign : Bool}
    {j : Fin m} {α : Space j.val} {f : Fin m × Space j.val}
    (hf : f ∈ termFactors (displayedTerms C γ sign j α)) :
    f ∈ termFactors (labelTerms C γ sign j.val (Nat.le_of_lt_succ j.castSucc.isLt) α) := by
  unfold displayedTerms at hf
  split_ifs at hf
  · simp [termFactors, TaylorTerm.monomial] at hf
  · simp [termFactors, TaylorTerm.monomial] at hf
  · exact hf

section

variable (F) (C : PacketCore Tag F n b) (γ : Space m)
  (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))

/-- Each main occurrence of the displayed overlay is requested in the native source. -/
theorem displayed_requested_occurrence (R Q : PacketRequest m n k b) {sign : Bool} {α : PacketLabel m}
    (h : (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).RequestedMainLabel sign α) :
    (displayedSourceRequest F C γ scaleCoeff scaleRep R).RequestedMainLabel sign α := by
  rcases h with label | use
  · exact Or.inl (displayedOutputLabels_subset_sourceLabels F C γ scaleCoeff R label)
  · exact Or.inr use

/-- A Taylor factor reads the owner and region of the main occurrence
whose value is being evaluated. Source: 03-separation.tex:91–147;
04-calculus.tex:95–109,315–354. -/
theorem displayedFactor_of_demand {L M W : PacketRequest m n k b}
    {T : PacketTest F n b W} {sign : Bool} {j : Fin m}
    {α β : Space j.val} {l : Fin m} {z : ℂ}
    (listed : ∀ x ∈ L.labels, ∀ u ∈ taylorFactorUses C γ x, u ∈ M.domainUses)
    (uses : ∀ v ∈ L.domainUses, ∀ u ∈ taylorFactorUsesAt C γ v, u ∈ M.domainUses)
    (main : T.MainDemandAt L sign ⟨j.castSucc, α⟩ z)
    (factor : (⟨sign, ⟨j.castSucc, β⟩, some l, j, .band⟩ : PacketDomainUse m) ∈
      taylorFactorUses C γ (sign, ⟨j.castSucc, α⟩)) :
    T.BackgroundDemandAt M l sign ⟨j.castSucc, β⟩ z := by
  rcases main with ⟨owner, coeff, label, key, point⟩ |
    ⟨u, asked, node, side, label, owned, point⟩
  · have ownerEq : owner = j :=
      Fin.ext (congrArg (fun x : PacketLabel m => x.1.val) label).symm
    subst owner
    exact ⟨_, listed _ key _ factor, rfl, rfl, rfl, Or.inl rfl, point⟩
  · let v : PacketDomainUse m := ⟨sign, ⟨j.castSucc, β⟩, some l, u.owner, u.region⟩
    have read : v ∈ taylorFactorUsesAt C γ u := by
      unfold taylorFactorUsesAt
      rw [if_pos node, side, label]
      exact List.mem_map.mpr ⟨_, factor, rfl⟩
    have ownsFactor : v.Owned := by
      unfold PacketDomainUse.Owned at owned ⊢
      rw [label] at owned
      exact owned
    exact ⟨v, uses u asked v read, rfl, rfl, rfl, ownsFactor,
      by simpa only [side] using point⟩

/-- Both kinds of main occurrence put the point below the side used
for the background data. Source: 02-flags.tex:581–634 and
03-separation.tex:91–147. -/
theorem displayed_demand_below {W L : PacketRequest m n k b} {T : PacketTest F n b W}
    {sign : Bool} {j : Fin m} {α : Space j.val} {z : ℂ}
    (h : T.MainDemandAt L sign ⟨j.castSucc, α⟩ z) :
    z ∈ (T.geometry.room sign j).belowSide := by
  rcases h with ⟨i, β, eq, _, hz⟩ | ⟨v, _, _, hs, he, ho, hz⟩
  · have hji : j = i := Fin.castSucc_injective _ (congrArg Sigma.fst eq)
    subst i
    exact hz
  · rw [← hs]
    exact displayedUse_belowSide T v j (by rw [he]; rfl) ho hz

/-- All factors of an evaluated Taylor term have the original evaluations
at that point. Source: 04-calculus.tex:95–109,315–354. -/
theorem displayed_factor_mem {R Q : PacketRequest m n k b}
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    {sign : Bool} {j : Fin m} {α : Space j.val} {z : ℂ}
    (hd : z ∈ (displayedEvaluationOfBase F C γ scaleCoeff scaleRep hRQ E).domain
      sign ⟨j.castSucc, α⟩) :
    ∀ f ∈ termFactors (displayedTerms C γ sign j α),
      z ∈ E.backgroundRawDomain f.1 sign ⟨j.castSucc, f.2⟩ := by
  intro f hf
  unfold displayedTerms at hf
  split_ifs at hf with h0 hagree
  · simp [termFactors, TaylorTerm.monomial] at hf
  · simp [termFactors, TaylorTerm.monomial] at hf
  · exact displayedFactorRegion_factor E γ sign j α h0 hagree
      (displayedEvaluationOfBase_factorRegion F C γ scaleCoeff scaleRep hRQ E sign _ hd) f hf

/-- A Taylor term's factor is requested in this very band.
Source: 03-separation.tex:91–147 and 04-calculus.tex:315–354,407–415. -/
theorem displayed_background_at {R Q : PacketRequest m n k b}
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} {sign : Bool} {j : Fin m} {α : Space j.val}
    (hp : (sign, ⟨j.castSucc, α⟩) ∈ displayedOutputLabels F C γ scaleCoeff R)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).belowSide)
    {f : Fin m × Space j.val}
    (hf : f ∈ termFactors (displayedTerms C γ sign j α) ∨ f.2 = 0) :
    T.BackgroundDemandAt Q f.1 sign ⟨j.castSucc, f.2⟩ z := by
  refine ⟨PacketDomainUse.mk sign ⟨j.castSucc, f.2⟩ (some f.1) j .band, hRQ.2.2.2.1 _
    (taylorFactorUses_subset_of_label F C γ scaleCoeff scaleRep R hp _ ?_),
    rfl, rfl, rfl, Or.inl rfl, hz⟩
  unfold taylorFactorUses
  rw [dif_pos (show j.castSucc.val < m from j.isLt)]
  rcases hf with h | h
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨f,
      Finset.mem_toList.mpr (mem_termFactors_labelTerms h), rfl⟩)
  · rw [h]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨f.1, List.mem_finRange _, rfl⟩)

/-- A factor of a displayed occurrence is available on that occurrence's
actual region, including an incoming fringe. -/
theorem displayed_background_at_occurrence {R Q W : PacketRequest m n k b}
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} {U : PacketTest F n b W}
    (owner : ∀ sign j region, U.ownerRegion sign j region ⊆ T.ownerRegion sign j region)
    {sign : Bool} {j : Fin m} {α : Space j.val} {z : ℂ}
    (main : U.MainDemandAt (displayedMergeRequest F C γ scaleCoeff scaleRep R Q)
      sign ⟨j.castSucc, α⟩ z)
    {f : Fin m × Space j.val}
    (needed : f ∈ termFactors (displayedTerms C γ sign j α) ∨ f.2 = 0) :
    T.BackgroundDemandAt Q f.1 sign ⟨j.castSucc, f.2⟩ z := by
  refine displayedFactor_of_demand F C γ ?_ ?_ (PacketTest.mainDemandAt_mono owner main) ?_
  · intro x hx u hu
    exact hRQ.2.2.2.1 u (taylorFactorUses_subset_of_label F C γ scaleCoeff scaleRep R hx u hu)
  · intro v hv u hu
    by_cases main : v.backgroundNode = none
    · exact hRQ.2.2.2.1 u (taylorFactorUses_subset_of_use F C γ scaleCoeff scaleRep R hv main u hu)
    · unfold taylorFactorUsesAt at hu
      rw [if_neg main] at hu
      exact (List.not_mem_nil hu).elim
  · unfold taylorFactorUses
    rw [dite_eq_left (show j.castSucc.val < m from j.isLt)]
    rcases needed with factor | zero
    · exact List.mem_append_left _ (List.mem_map.mpr
        ⟨f, Finset.mem_toList.mpr (mem_termFactors_labelTerms factor), rfl⟩)
    · rw [zero]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨f.1, List.mem_finRange _, rfl⟩)

#print axioms displayedFactor_of_demand
#print axioms displayed_background_at_occurrence

/-- Every factor of a displayed label of the source request is a requested
background label of the source request. -/
theorem displayedFactor_requested (L : PacketRequest m n k b) {sign : Bool} {j : Fin m}
    {α : Space j.val}
    (hp : (sign, ⟨j.castSucc, α⟩) ∈ displayedOutputLabels F C γ scaleCoeff L)
    {f : Fin m × Space j.val} (hf : f ∈ termFactors (displayedTerms C γ sign j α)) :
    RequestedBackgroundLabel (displayedSourceRequest F C γ scaleCoeff scaleRep L) sign j f.2 f.1 := by
  refine ⟨PacketDomainUse.mk sign ⟨j.castSucc, f.2⟩ (some f.1) j PacketRegion.band,
    taylorFactorUses_subset_of_label F C γ scaleCoeff scaleRep L hp _ ?_, rfl, rfl, rfl, Or.inl rfl⟩
  unfold taylorFactorUses
  rw [dif_pos (show (j.castSucc : Fin (m + 1)).val < m from j.isLt)]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨f, Finset.mem_toList.mpr
    (mem_termFactors_labelTerms hf), rfl⟩)

/-- Every current background of a displayed label's band is a requested
background label of the source request. -/
theorem displayedBackground_requested (L : PacketRequest m n k b) {sign : Bool} {j : Fin m}
    {α : Space j.val}
    (hp : (sign, ⟨j.castSucc, α⟩) ∈ displayedOutputLabels F C γ scaleCoeff L)
    (l : Fin m) :
    RequestedBackgroundLabel (displayedSourceRequest F C γ scaleCoeff scaleRep L) sign j 0 l := by
  refine ⟨PacketDomainUse.mk sign ⟨j.castSucc, 0⟩ (some l) j PacketRegion.band,
    taylorFactorUses_subset_of_label F C γ scaleCoeff scaleRep L hp _ ?_, rfl, rfl, rfl, Or.inl rfl⟩
  unfold taylorFactorUses
  rw [dif_pos (show (j.castSucc : Fin (m + 1)).val < m from j.isLt)]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩)

/-- A requested main occurrence contributes its Taylor factors with the
same owner and region. Source: 03-separation.tex:91–147;
04-calculus.tex:95–109,315–354. -/
theorem displayedFactor_requested_of_occurrence
    {R Q : PacketRequest m n k b} {sign : Bool} {j : Fin m} {α : Space j.val}
    (requested : (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).RequestedMainLabel
      sign ⟨j.castSucc, α⟩) {f : Fin m × Space j.val}
    (needed : f ∈ termFactors (displayedTerms C γ sign j α) ∨ f.2 = 0) :
    RequestedBackgroundLabel (displayedSourceRequest F C γ scaleCoeff scaleRep R) sign j f.2 f.1 := by
  let factor : PacketDomainUse m := ⟨sign, ⟨j.castSucc, f.2⟩, some f.1, j, .band⟩
  have selected : factor ∈ taylorFactorUses C γ (sign, ⟨j.castSucc, α⟩) := by
    unfold taylorFactorUses
    rw [dite_eq_left (show j.castSucc.val < m from j.isLt)]
    rcases needed with member | zero
    · exact List.mem_append_left _ (List.mem_map.mpr
        ⟨f, Finset.mem_toList.mpr (mem_termFactors_labelTerms member), rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr
        ⟨f.1, List.mem_finRange _, by simp only [factor, zero]; rfl⟩)
  rcases requested with label | ⟨v, used, main, side, head, owns⟩
  · exact ⟨factor, taylorFactorUses_subset_of_label F C γ scaleCoeff scaleRep R label _ selected,
      rfl, rfl, rfl, Or.inl rfl⟩
  · let use : PacketDomainUse m := { factor with owner := v.owner, region := v.region }
    have member : use ∈ taylorFactorUsesAt C γ v := by
      unfold taylorFactorUsesAt
      rw [if_pos main, side, head]
      exact List.mem_map.mpr ⟨factor, selected, rfl⟩
    have ownsFactor : use.Owned := by
      unfold PacketDomainUse.Owned at owns ⊢
      rw [head] at owns
      exact owns
    exact ⟨use, taylorFactorUses_subset_of_use F C γ scaleCoeff scaleRep R used main _ member,
      rfl, rfl, rfl, ownsFactor⟩

#print axioms displayedFactor_requested_of_occurrence

end

end Hilbert16.ExponentialMonomial
