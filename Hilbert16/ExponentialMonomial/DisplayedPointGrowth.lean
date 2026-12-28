import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.TaylorCoverage
import Hilbert16.ExponentialMonomial.TaylorGrowth
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorRoomPoint
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.LateralMonomial
/-!
# Pointwise jet bounds of the displayed raws

Every displayed raw is a finite sum of Taylor terms at its band: the root and
the on-path tails are single monomial terms, and the off-path raws are their
Taylor terms. At a test input their jets are therefore bounded by the growth
bound of these terms, from the base factor and background jets and the
later scales.
Source: 04-calculus.tex:101–109,315–354.
-/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- An evaluation's jet is the jet of any representative, with its lift, of an
equal lifted function. -/
theorem liftedEvaluation_jet_eq_rep_of_eq {d : ℕ} {g g' : LiftedFunction Tag d} (heq : g = g')
    {D : Set ℂ} {input : ℂ → ComplexSpace d} (V : LiftedEvaluation g D input) {z : ℂ}
    (hz : z ∈ D) (r : g'.Representative) (htag : g'.tag r = V.lift)
    (hx : input z ∈ g'.domain r) (w : List (ComplexDerivativeSlot d)) :
    V.jet w z = complexIndependentJet w (g'.value r) (input z) := by
  subst heq
  exact liftedEvaluation_jet_eq_rep V hz r htag hx w

theorem termFactors_monomial {d : ℕ} (μ : Space m) :
    termFactors [(TaylorTerm.monomial μ : TaylorTerm m d)] = ∅ := by
  simp [termFactors, TaylorTerm.monomial]

section CurrentTaylor

variable {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}

/-- A current room as the Taylor room of one monomial term. -/
def currentTaylorRoom (s : CurrentRoom C sign band) (μ : Space m) :
    TaylorRoom C sign band [TaylorTerm.monomial μ] where
  room := s
  factor := fun f => absurd f.2 (by simp [termFactors, TaylorTerm.monomial])
  factor_lift := fun f => absurd f.2 (by simp [termFactors, TaylorTerm.monomial])

theorem currentTaylorRoom_domain (s : CurrentRoom C sign band) (μ : Space m) :
    (currentTaylorRoom s μ).domain = s.domain := by
  ext x
  rw [TaylorRoom.mem_domain]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, fun f => absurd f.2 (by simp [termFactors, TaylorTerm.monomial])⟩

/-- The monomial of a current room is the value of its Taylor room when the
exponent vanishes before the band. -/
theorem currentTaylorRoom_value (s : CurrentRoom C sign band) {μ : Space m}
    (hμ : ∀ l, l < band → μ l = 0) :
    (currentTaylorRoom s μ).value = s.monomialValue μ := by
  funext x
  simp only [TaylorRoom.value, List.attach_cons, List.attach_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, List.map]
  simp only [TaylorRoom.termValue, TaylorTerm.monomial, List.attach_nil, List.map_nil,
    List.prod_nil, mul_one, one_mul, Pi.zero_apply, Nat.cast_zero, zero_mul,
    Finset.sum_const_zero, Complex.exp_zero, CurrentRoom.monomialValue]
  congr 2
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro l _ hl
  have hlt : l < band := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hl
  simp [hμ l hlt, currentTaylorRoom]

end CurrentTaylor

section

variable (F) (C : PacketCore Tag F n b) (γ : Space m)
  (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
  {R Q : PacketRequest m n k b}
  (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
  {T : PacketTest F n b Q} (E : PacketEvaluation C T)

/-- The jets of a displayed raw at a test point of its band room are bounded
by the growth bound of its terms. Off its open evaluation domain the
chosen jet vanishes. Source: 04-calculus.tex:95–109,288–304,315–354. -/
theorem displayedRaw_jet_le (sign : Bool) (j : Fin m) (α : Space j.val) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (w : List (ComplexDerivativeSlot (n + k))) {G Y : ℝ} (hG : 0 ≤ G) (hY : 0 ≤ Y)
    (hfac : ∀ f ∈ termFactors (displayedTerms C γ sign j α), ∀ v, v.Sublist w →
      ‖(E.backgroundRaw f.1 sign ⟨j.castSucc, f.2⟩).jet v z‖ ≤ Real.exp G)
    (hbgj : ∀ l v, v.Sublist w → ‖(E.background sign j l).jet v z‖ ≤ Real.exp G)
    (hscale : ∀ l, j ≤ l → ‖(T.geometry.determination sign j).scale l z‖ ≤ Real.exp (Y + 1))
    (hbgv : ∀ τ ∈ displayedTerms C γ sign j α, ∀ l, τ.background l ≠ 0 →
      ((T.geometry.determination sign j).background z l).re ≤ Y)
    (hre : ∀ l, j ≤ l → |((T.geometry.determination sign j).scale l z).re| ≤ Y) :
    ‖((displayedEvaluationOfBase F C γ scaleCoeff scaleRep hRQ E).raw sign
      ⟨j.castSucc, α⟩).jet w z‖ ≤
      taylorGrowthBound F (displayedTerms C γ sign j α) w.length G Y := by
  set E' := displayedEvaluationOfBase F C γ scaleCoeff scaleRep hRQ E with hE'
  by_cases hzD : z ∈ E'.domain sign ⟨j.castSucc, α⟩
  case neg =>
    rw [displayedEvaluationOfBase_jet_off F C γ scaleCoeff scaleRep hRQ E sign _ w hzD, norm_zero]
    unfold taylorGrowthBound
    apply List.sum_nonneg
    intro x hx
    obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hx
    have hscale0 := scaleGrowthBound_nonneg F w.length G Y
    unfold termGrowthBound termBoundShape
    positivity
  have hlift : E'.lift sign j = E.lift sign j := rfl
  have hrawlift : (E'.raw sign ⟨j.castSucc, α⟩).lift = E.lift sign j := E'.raw_lift sign j α
  have hm : (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≠ m := ne_of_lt j.isLt
  have hband : labelBand ⟨j.castSucc, α⟩ hm = j := Fin.ext rfl
  by_cases h0 : j.val = 0
  · -- root: the symmetric monomial
    have hjF : j = C.firstBand := Fin.ext (h0.trans C.firstBand_zero.symm)
    subst hjF
    have hterms : displayedTerms C γ sign C.firstBand α = [TaylorTerm.monomial γ] := by
      simp [displayedTerms, h0]
    have hraw := displayedRaw_of_root F C γ scaleCoeff scaleRep sign ⟨C.firstBand.castSucc, α⟩ h0
    obtain ⟨s, hx, hslift, -, -⟩ := exists_band_room E sign C.firstBand hz
    have hjet := liftedEvaluation_jet_eq_rep_of_eq hraw (E'.raw sign ⟨C.firstBand.castSucc, α⟩) hzD
      (⟨sign, s⟩ : (symmetricMonomial C γ).Representative) (hslift.trans hrawlift.symm) hx w
    rw [hjet]
    have hval := currentTaylorRoom_value s (μ := γ) (fun l hl => absurd hl (by
      have : C.firstBand.val ≤ l.val := by omega
      exact not_lt.mpr this))
    change ‖complexIndependentJet w (s.monomialValue γ) (T.input z)‖ ≤ _
    rw [← hval, hterms]
    exact (currentTaylorRoom s γ).jet_le_growthBound E hslift hz
      (by rw [currentTaylorRoom_domain]; exact hx) w hG hY
      (fun f => absurd f.2 (by simp [termFactors, TaylorTerm.monomial]))
      hbgj hscale (fun τ hτ l hl => absurd (by simp only [List.mem_singleton] at hτ; subst hτ; rfl) hl) hre
  by_cases hagree : labelAgrees γ ⟨j.castSucc, α⟩
  · -- tail monomial
    have hterms : displayedTerms C γ sign j α = [TaylorTerm.monomial (tailExponent γ j)] := by
      simp [displayedTerms, h0, hagree]
    have hraw : displayedRaw F C γ scaleCoeff scaleRep sign ⟨j.castSucc, α⟩ =
        bandMonomial C sign j (tailExponent γ j) :=
      displayedRaw_of_tail F C γ scaleCoeff scaleRep sign ⟨j.castSucc, α⟩ h0 hm hagree
    obtain ⟨s, hx, hslift, -, -⟩ := exists_band_room E sign j hz
    have hjet := liftedEvaluation_jet_eq_rep_of_eq hraw (E'.raw sign ⟨j.castSucc, α⟩) hzD
      (s : (bandMonomial C sign j (tailExponent γ j)).Representative)
      (hslift.trans hrawlift.symm) hx w
    rw [hjet]
    have hval := currentTaylorRoom_value s (tailExponent_earlier γ j)
    change ‖complexIndependentJet w (s.monomialValue (tailExponent γ j)) (T.input z)‖ ≤ _
    rw [← hval, hterms]
    exact (currentTaylorRoom s (tailExponent γ j)).jet_le_growthBound E hslift hz
      (by rw [currentTaylorRoom_domain]; exact hx) w hG hY
      (fun f => absurd f.2 (by simp [termFactors, TaylorTerm.monomial]))
      hbgj hscale (fun τ hτ l hl => absurd (by simp only [List.mem_singleton] at hτ; subst hτ; rfl) hl) hre
  · -- off-path Taylor raw
    have hterms : displayedTerms C γ sign j α =
        labelTerms C γ sign j.val (Nat.le_of_lt_succ j.castSucc.isLt) α := by
      simp [displayedTerms, h0, hagree]
    have hraw : displayedRaw F C γ scaleCoeff scaleRep sign ⟨j.castSucc, α⟩ =
        taylorLifted C sign j (labelTerms C γ sign j.val (Nat.le_of_lt_succ j.castSucc.isLt) α) :=
      displayedRaw_of_offPath F C γ scaleCoeff scaleRep sign ⟨j.castSucc, α⟩ h0 hm hagree
    have hfacdom := displayedFactorRegion_factor E γ sign j α h0 hagree
      (displayedEvaluationOfBase_factorRegion F C γ scaleCoeff scaleRep hRQ E sign _ hzD)
    obtain ⟨rep⟩ := taylorLifted_coverage_at E sign j _ hz hfacdom
    have hjet := liftedEvaluation_jet_eq_rep_of_eq hraw (E'.raw sign ⟨j.castSucc, α⟩) hzD
      rep.representative (rep.same_lift.trans hrawlift.symm) rep.contains w
    rw [hjet]
    have hb := TaylorRoom.jet_le_growthBound E rep.representative rep.same_lift hz rep.contains
      w hG hY (fun f => ⟨hfacdom f.1 f.2, hfac f.1 (by rw [hterms]; exact f.2)⟩) hbgj hscale
      (fun τ hτ => hbgv τ (by rw [hterms]; exact hτ)) hre
    rw [hterms]
    exact hb

end

end Hilbert16.ExponentialMonomial
