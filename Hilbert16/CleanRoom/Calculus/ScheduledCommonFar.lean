import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarReads
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PreparedFirstBandFromWindowReads
import Hilbert16.CleanRoom.Calculus.PreparedWindowBandSeams
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RealRays
import Hilbert16.CleanRoom.Calculus.RealSquareAngularRead
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledCommonEquations
import Hilbert16.CleanRoom.Calculus.ScheduledCommonPoints
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideReads
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-! # The common ordinary neighborhood of the real square

At a fixed order use the first band of the equation selection. The
intersection of its ordinary neighborhood with the chart room gives
a single family of real strips. The size of the strips is chosen
before their jet orders and the physical leads.
Source: `03-separation.tex:91–147`, `04-calculus.tex:46–77,540–605,663–694,795–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth CoreSquare

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {near : Set (ComplexSpace (n + q))}

theorem PreparedFirstBandReadsAt.fewerWords {C D : PacketCore Tag F n b}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power reserve : ℝ} {reserve0 : 0 ≤ reserve}
    {Q W R : PacketRequest m n k b}
    (read : PreparedFirstBandReadsAt C D mark power Q W reserve reserve0)
    (sub : R.derivatives ⊆ Q.derivatives) : PreparedFirstBandReadsAt C D mark power R W reserve reserve0 := by
  intro hard
  obtain ⟨physical, physical0, atFamily⟩ := read hard
  refine ⟨physical, physical0, ?_⟩
  intro ι B
  dsimp only
  intro seed within ordinary carried marks
  obtain ⟨M, M0, final⟩ := atFamily B seed within ordinary carried marks
  refine ⟨M, M0, fun weight ε ε0 => ?_⟩
  obtain ⟨far, common, reads⟩ := final weight ε ε0
  refine ⟨far, common, fun i sign t clear after target => ?_⟩
  obtain ⟨rep, band⟩ := reads i sign t clear after target
  exact ⟨rep, band.ofWords sub⟩

set_option maxHeartbeats 2600000 in
theorem CommonEquationSelections.far (selections : CommonEquationSelections S V)
    (service : RoomService V near) :
    ∃ U : Set (Space (n + q)), IsOpen U ∧ Fin.append b u ∈ U ∧
      ∀ (R : PacketRequest m (n + q) k (Fin.append b u)) c,
        ∃ M : ℝ, 0 < M ∧ FarReadsIn V.chart (S.tuple.core c).toPacketAtlas R U M := by
  obtain ⟨cap, pos, area, below, opened, centre, chooseAt⟩ :=
    selections (service.ceiling 0) (service.ceiling_positive 0)
  obtain ⟨box, U, compact, fit, openU, inU, strips⟩ := exists_pointStrips_slow (Fin.append b u)
    (service.neighbourhood.opened.inter opened) ⟨service.neighbourhood.contains, centre⟩
  refine ⟨U, openU, inU, fun R c => ?_⟩
  let words := R.derivatives.sup List.length
  obtain ⟨paid, _, leads, leads0, selected⟩ := chooseAt words
  let Q := windowWordRequest m k (Fin.append b u) words paid 0 Finset.univ pos
  obtain ⟨req, _, _, angles, inside, answer⟩ := selected 0
  let W := req c
  obtain ⟨reserve, reserve0, _, window⟩ := answer c
  have sub : R.derivatives ⊆ Q.derivatives :=
    fun _ mem => Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr (Finset.le_sup (f := List.length) mem)
  have read := (window.preparedFirstBand (leads0 c)).fewerWords (R := R) sub
  let reference := W.familyAdmission reserve reserve0
  obtain ⟨jets, gap, gap0, rays⟩ := service.realRays S.contextData.regime (max W.jetOrder W.taylorOrder)
    reference (le_max_left _ _) (le_max_right _ _) (fun j => (angles c j).trans_le (below j))
  have quarter : 0 < W.backstep / 4 := by linarith [W.backstep_positive]
  have subRoom : box ⊆ near ∩ W.ordinary.larger := fun x hx => ⟨(fit hx).1, inside c (fit hx).2⟩
  exact farReads_of_along (farSequenceReads_on_preparedFirstBand S.contextData.regime
    V.toWideChart.level_nonneg V.toWideChart.region ((S.tuple.background c).trans V.background.symm)
    ((S.tuple.logarithm c).trans V.logarithm.symm) R W reserve0 read gap0 rays compact subRoom (strips _ quarter))

def CoreSquare.CommonRegionReads (Y : CoreSquare P) : Prop :=
  ∃ N : Set (Space (n + q)), IsOpen N ∧ Fin.append b u ∈ N ∧ ∀ d, ∃ M : ℝ, 0 < M ∧
    ∀ weight ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ v ∈ N, ∀ p ∈ farFree F T, ∀ z : Space ((n + k) + q),
      squareRealProjection n k q z = Fin.append v p →
        SquareRealRead Y d M weight ε z (fun l => Real.log (p l)) (Blueprint.complexify v)

theorem CommonEquationSelections.region (selections : CommonEquationSelections S V)
    (service : RoomService V near) (X : WideSquare S V.toWideChart) : X.square.CommonRegionReads := by
  obtain ⟨U, opened, centre, read⟩ := selections.far service
  let N := X.square.context.ordinaryDomain ∩ ⋂ c, U ∩ (X.square.core c).ordinaryDomain
  have openN : IsOpen N := X.square.context.ordinaryDomain_open.inter
    (isOpen_iInter_of_finite fun c => opened.inter (X.square.core c).ordinaryDomain_open)
  have inN : Fin.append b u ∈ N :=
    ⟨X.square.context.ordinary_contains, mem_iInter.mpr fun c => ⟨centre, (X.square.core c).ordinary_contains⟩⟩
  refine ⟨N, openN, inN, fun d => ?_⟩
  let R := squareRealJetDemand (squareBase m n q k (Fin.append b u)) d
  choose M positive bounds using read R
  have small (c : Fin q) : FarReadsIn X.square.context (X.square.core c).toPacketAtlas R U (M c) := by
    rw [X.context, X.square.atlas c, ← S.equations c]
    exact bounds c
  have region : farFree F X.level ⊆ X.square.context.freeDomain := by rw [X.context]; exact subset_rfl
  exact regionRead_at X.square X.level_nonneg region d (fun _ => U) M positive small

theorem CommonEquationSelections.points (selections : CommonEquationSelections S V)
    (service : RoomService V near) (X : WideSquare S V.toWideChart) : X.square.CommonPointReads := by
  obtain ⟨N, opened, centre, read⟩ := selections.region service X
  refine ⟨N, opened, centre, fun d => ?_⟩
  obtain ⟨bound, bound0, far⟩ := read d
  exact ⟨0, pointReadsIn_of S.contextData.regime bound0 far⟩

#print axioms CommonEquationSelections.region
#print axioms PreparedFirstBandReadsAt.fewerWords
#print axioms CommonEquationSelections.far
#print axioms CommonEquationSelections.points

end Hilbert16.CleanRoom
