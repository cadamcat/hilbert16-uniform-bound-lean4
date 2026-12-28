import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.GraphRules
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.NormalizationGrowth
import Hilbert16.CleanRoom.Calculus.OtherSign
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RealRayReads
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.PrefixSupport
/-! # The sheets over all bands are read

At and above the real ray the sheets are read along the served trials. Below it the first bands of the two signs have one
determination, with the same logarithms, so the sheet of the other sign is read there. Together the sheets over all far points at or
below the sides are read.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–205,276–277`; `04-calculus.tex:46–77,90–127,233–241,675–687,905–977`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.Retest (FlagExponent)
open scoped Topology

section First

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore Tag F n b} {W : PacketRequest m n k b}
  {T : PacketTest F n b W}

/-- The first bands of the two signs have one determination. -/
theorem first_lift (seed : PacketFlagEvaluation K T) (sign sign' : Bool) {j : Fin m} (first : j.val = 0) : seed.lift sign j = seed.lift sign' j := by
  obtain rfl : j = K.firstBand := Fin.ext (first.trans K.firstBand_zero.symm)
  cases sign <;> cases sign'
  · rfl
  · exact seed.root_lifts.symm
  · exact seed.root_lifts
  · rfl

/-- At a point of the first rooms of both signs the backgrounds have the same values. Source: `04-calculus.tex:141–173,233–241`. -/
theorem first_backgrounds (seed : PacketFlagEvaluation K T) {sign sign' : Bool} {j : Fin m} (first : j.val = 0) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) (hz' : z ∈ (T.geometry.room sign' j).domain) (l : Fin m) :
    (T.geometry.determination sign j).background z l = (T.geometry.determination sign' j).background z l := by
  obtain ⟨r⟩ := exists_representative (seed.background sign j l) hz
  obtain ⟨r'⟩ := exists_representative (seed.background sign' j l) hz'
  have value := (evaluation_jet (seed.background sign j l) hz r []).symm.trans (seed.background_identity sign j l z hz)
  have value' := (evaluation_jet (seed.background sign' j l) hz' r' []).symm.trans (seed.background_identity sign' j l z hz')
  rw [← value, ← value']
  have lift := seed.background_lift sign j l
  have lift' := (seed.background_lift sign' j l).trans (first_lift seed sign' sign first)
  clear value value'
  revert r r'
  rw [lift, lift', K.background_raw_identity, K.background_raw_identity]
  intro r r'
  exact (root_signs_at (K.backgroundAtlas l) (α := ⟨j.castSucc, 0⟩) (Fin.ext first) r r').eq_of_nhds

/-- At a point of the first rooms of both signs all logarithms agree. Source: `02-flags.tex:352–364`; `04-calculus.tex:141–173,233–241`. -/
theorem first_logarithms (seed : PacketFlagEvaluation K T) {sign sign' : Bool} {j : Fin m} (first : j.val = 0) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) (hz' : z ∈ (T.geometry.room sign' j).domain) (l : Fin m) :
    (T.geometry.determination sign j).logarithm l z = (T.geometry.determination sign' j).logarithm l z := by
  induction l using WellFoundedGT.induction with
  | ind l ih =>
    have dom := T.geometry.domain_inside sign j hz
    have dom' := T.geometry.domain_inside sign' j hz'
    by_cases free : l ∈ range F.freeNode
    · obtain ⟨a, rfl⟩ := free
      rw [(T.geometry.determination sign j).free_identity z dom, (T.geometry.determination sign' j).free_identity z dom']
    · rw [(T.geometry.determination sign j).dependency_identity z dom l free, (T.geometry.determination sign' j).dependency_identity z dom' l free,
        first_backgrounds seed first hz hz' l]
      refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
      by_cases later : l < i
      · rw [ih i later]
      · rw [F.triangular l i (not_lt.mp later)]
        simp

/-- The first bands of the two signs have one size. -/
theorem first_ownSize (seed : PacketFlagEvaluation K T) {sign sign' : Bool} {j : Fin m} (first : j.val = 0) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) (hz' : z ∈ (T.geometry.room sign' j).domain) : ownSize T sign j z = ownSize T sign' j z := by
  classical
  have none : T.path.enteringExceptional j = 0 := by simp [FreePath.enteringExceptional, first]
  have scale : (T.geometry.determination sign j).scale j z = (T.geometry.determination sign' j).scale j z :=
    congrArg Complex.exp (first_logarithms seed first hz hz' j)
  simp only [ownSize, none, ite_self, scale]

end First

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}
  {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool}

/-- The old function of an atlas at the root is read on the sheets of the first band also below the real ray.
Source: `04-calculus.tex:90–109,233–241`. -/
def RootRead (A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)) (T : PacketTest F n b c) (lift : Bool → Fin m → G.Lift) : Prop :=
  ∀ (sign : Bool) (j : Fin m), j.val = 0 → ∀ z ∈ (T.geometry.room sign j).domain,
    ∀ s : VectorRepresentativeAt (G.atDepth sign j.castSucc) (lift sign j) (T.input z),
      (∀ sign' (s' : VectorRepresentativeAt (G.atDepth sign' j.castSucc) (lift sign' j) (T.input z)),
        Nonempty (RepresentativeAt (A₀.raw sign' ⟨j.castSucc, 0⟩) (G.erase (lift sign' j)) ((G.atDepth sign' j.castSucc).graphInput s'.representative (T.input z))) →
        Nonempty (RepresentativeAt (A₀.raw sign ⟨j.castSucc, 0⟩) (G.erase (lift sign j)) ((G.atDepth sign j.castSucc).graphInput s.representative (T.input z))))

/-- The sheets over all far points at or below the sides are read, beyond one level.
Source: `03-separation.tex:91–205,276–277`; `04-calculus.tex:46–77,90–127,223–241,675–687,905–977`. -/
theorem SheetService.exists_bands_read (X : SheetService G V mark branch J ρ O A (N + 1)) (rules : GraphRules G)
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j) (rooms : A.InAngularRooms) (order : m + 3 ≤ c.taylorOrder)
    {t t₀ : Finset (OldItem m q)} {H : RateThreshold m} {size size₀ : ι → Bool → Fin m → ℂ → ℝ} {K K₀ p p₀ c₀ η : ℝ} (K0 : 0 < K₀)
    (p0 : 0 < p₀) (η0 : 0 < η) (placed : X.Placed (contextSymbols S) A₀ clean t N H size K p)
    (placed₀ : X.Placed (contextSymbols S) A₀ clean t₀ 0 H size₀ K₀ p₀)
    (signs : ∀ i sign sign' (j : Fin m) z, ownSize (A.test i) sign j z = ownSize (A.test i) sign' j z → j.val = 0 →
      size i sign j z = size i sign' j z)
    (equations : ∀ r, OldItem.raw (.equation r) 0 ∈ t₀) (main : OldItem.raw .main 0 ∈ t) (regular : RegularBelow S J c₀ η)
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → mark φ sign j = mark φ sign' j) :
    ∃ L, ∀ (K' : PacketCore G.Lift F n b) (seed : ∀ i, PacketFlagEvaluation K' (A.test i)),
      (∀ sign j l, K'.logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l)) →
      (∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).domain → X.far.Ready (A.test i).path z.re →
        H.Ready (A.test i).path z.re → Far (A.test i).path L z.re →
        ∀ l, SameGermAt (K'.logarithm sign j l) ((seed i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z)) →
      (∀ i, RootRead A₀ (A.test i) (mark (A.test i).path.freeLog)) →
      BandsRead A₀ clean A (fun i => mark (A.test i).path.freeLog) t N ⟨X.far.comparisons ++ (H.comparisons ++ (farThreshold m L).comparisons)⟩
        c₀ (max 1 X.size) size (fun i sign j z => K * defectSize ((A.test i).geometry.determination sign j) j p z) := by
  obtain ⟨L₁, read₁⟩ := X.exists_read (symbols := contextSymbols S) rules erased rooms order K0 p0 η0 placed placed₀ equations regular
  obtain ⟨L₂, read₂⟩ := X.exists_ray_read (symbols := contextSymbols S) rules erased rooms order K0 p0 η0 placed placed₀ equations regular
  let L := max L₁ L₂
  refine ⟨L, fun K' seed logs germs root i sign j z below ready => ?_⟩
  obtain ⟨readyX, rest⟩ := (RateThreshold.ready_append X.far _).mp ready
  obtain ⟨readyH, readyL⟩ := (RateThreshold.ready_append H (farThreshold m L)).mp rest
  have far := farThreshold_ready readyL
  by_cases height : 0 < signedHeight sign z
  · exact read₁ K' seed logs i sign j z below height readyX readyH (far.mono (le_max_left _ _))
      (germs i sign j z below.1 readyX readyH far)
  have low := not_lt.mp height
  -- only the first band reaches below the real ray
  have first : j.val = 0 := by
    by_contra later
    have start : (A.test i).geometry.commonStart < z.re := by
      rw [← (A.test i).geometry.common_start sign j]
      exact below.1.1
    have edge := (A.test i).geometry.entering_boundary sign j (Nat.pos_of_ne_zero later) z.re start
    have collar := ((A.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar_small z.re (by
      rw [(A.test i).geometry.common_start]; exact start)
    have := below.1.2.1
    linarith
  rcases low.eq_or_lt with zero | low
  · have real : z = (z.re : ℂ) := by
      refine Complex.ext (by simp) ?_
      rcases mul_eq_zero.mp (show lateralSign sign * z.im = 0 from zero) with h | h
      · cases sign <;> simp [lateralSign] at h
      · simpa using h
    have room := below.1
    rw [real] at room
    have germ := germs i sign j z below.1 readyX readyH far
    rw [real] at germ
    have h := read₂ K' seed logs i sign j z.re first room readyX readyH (far.mono (le_max_right _ _)) germ
    rw [← real] at h
    exact h
  have below' := below_other_sign (A.test i).geometry first below.1 low.le
  have h := read₁ K' seed logs i (!sign) j z below' (by rw [signedHeight_not]; linarith) readyX readyH (far.mono (le_max_left _ _))
    (germs i (!sign) j z below'.1 readyX readyH far)
  have lift := firstMarks (A.test i).path.freeLog (!sign) sign j first
  obtain ⟨s⟩ := exists_sheet_at (seed i) logs below.1 (germs i sign j z below.1 readyX readyH far j)
  have rep : Nonempty (RepresentativeAt (A₀.raw sign ⟨j.castSucc, 0⟩) (G.erase (mark (A.test i).path.freeLog sign j))
      ((G.atDepth sign j.castSucc).graphInput s.representative ((A.test i).input z))) := by
    obtain ⟨s', h'⟩ := h
    refine root i sign j first z below.1 s (!sign) s' ?_
    have label : (0 : FlagExponent m) ∈ readLabels (contextSymbols S) A₀ clean (!sign) .main j.castSucc.val := by
      refine ⟨zero_reached _ _ _, ?_⟩
      cases clean with
      | false => trivial
      | true => exact (nonnegExponents m).zero_mem
    obtain ⟨r, _⟩ := h'.raws .main 0 main trivial label
    rw [prefixOf_zero, sourceAtlas_band] at r
    exact ⟨r⟩
  rw [lift] at h
  have result := h.other_sign rules first s rep
  refine result.mono subset_rfl le_rfl le_rfl (le_of_eq ?_) (le_of_eq ?_)
  · exact signs i _ _ j z (first_ownSize (seed i) first below'.1 below.1) first
  · beta_reduce
    rw [defectSize_first _ first, defectSize_first _ first]

#print axioms first_logarithms
#print axioms SheetService.exists_bands_read

end Hilbert16.CleanRoom.Series
