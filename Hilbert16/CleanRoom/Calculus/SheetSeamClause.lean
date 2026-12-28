import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.CoherentBandAtlas
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.FamilySheets
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.GraphProductRoom
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.SheetClauses
import Hilbert16.CleanRoom.Calculus.SheetColumns
import Hilbert16.CleanRoom.Calculus.SheetFamily
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.SheetRules
import Hilbert16.CleanRoom.Calculus.SheetSeams
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalImplicitAtlas
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.Retest.FormalArray
/-! # The seams of the graph of the recorded sheets

On an owning fringe the next band has a recorded sheet at the mark of the member, and the two sheets differ, with
their derivatives, by a doubly exponential error in the own logarithm. On the last band the limiting analytic root
takes the place of the next sheet.
Source: `04-calculus.tex:923–925,971–996,1074–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The limiting analytic root on the independent inputs. Source: `04-calculus.tex:923–925,1074–1075`. -/
def limitRoot (k : ℕ) (L : OrdinaryImplicitLimit P) (y : ComplexSpace (n + k)) : ComplexSpace q :=
  fun i => L.complexInput (fun a => y (Fin.castAdd k a)) (Fin.natAdd n i)

/-- The complete limiting input at an independent input. -/
theorem limitRoot_input (L : OrdinaryImplicitLimit P) (y : ComplexSpace (n + k)) :
    (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y (limitRoot k L y)) =
      L.complexInput (fun a => y (Fin.castAdd k a)) := by
  funext i
  change ordinaryGraphInput y (limitRoot k L y) (Fin.castAdd k i) = _
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [ordinaryGraphInput, Fin.append_left]
    exact (L.complex_source (fun a => y (Fin.castAdd k a)) j).symm
  · simp only [ordinaryGraphInput, Fin.append_left, Fin.append_right, limitRoot]

theorem limitRoot_smooth (L : OrdinaryImplicitLimit P) {y : ComplexSpace (n + k)}
    (inside : (fun a => y (Fin.castAdd k a)) ∈ L.complexDomain) : ContDiffAt ℝ (⊤ : ℕ∞) (limitRoot k L) y := by
  let ordinary : ComplexSpace (n + k) →L[ℂ] ComplexSpace n :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd k i)
  let unknown : ComplexSpace (n + q) →L[ℂ] ComplexSpace q :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd n i)
  have root := (unknown.analyticAt _).comp ((L.complex_analytic _ inside).comp (ordinary.analyticAt y))
  exact (root.restrictScalars (𝕜 := ℝ)).contDiffAt

theorem limitRoot_zero (L : OrdinaryImplicitLimit P) {y : ComplexSpace (n + k)}
    (inside : (fun a => y (Fin.castAdd k a)) ∈ L.complexDomain) :
    limitField P (ordinaryGraphInput y (limitRoot k L y)) = 0 := by
  funext c
  change ((P.equation c).coefficient true 0).value
    ((ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y (limitRoot k L y))) = 0
  rw [limitRoot_input]
  exact L.equation true c _ inside

/-- The last atlas of the graph is the limiting analytic root. Source: `04-calculus.tex:923–925,1074–1075`. -/
theorem recordedGraph_terminal {Y : CentreScheme F n q} {K : SheetRule Tag m n k q} {unique : RecordsUnique P Y}
    {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {products : GraphProductRoom R L.realDomain}
    {real : RealSheetsRecorded S Y K R B products} (sign : Bool) :
    (recordedGraph Y K unique R B L products real).atDepth sign (Fin.last m) = terminalImplicitAtlas (PathLift Tag k) L := by
  change Fin.lastCases (motive := fun _ => LiftedVectorFunction (PathLift Tag k) (n + k) q)
    (terminalImplicitAtlas (PathLift Tag k) L)
    (fun band => coherentBandAtlas (fun a : RecordedIndex S Y K sign band => a.sheet) RecordedIndex.mark
      (RecordedIndex.agree unique)) (Fin.last m) = _
  exact Fin.lastCases_last

namespace SheetGraph

variable {G : SheetGraph X L weight} {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b Q ι}
  {V : Set (Space n)} {N broad M : ℕ} {ρ broadRadius C p : ℝ}

/-- The limiting sheet of a member is present on the last fringe: the sixth clause of the comparison contract.
Source: `04-calculus.tex:923–925`. -/
theorem terminalClause (G : SheetGraph X L weight) (inside : Q.ordinary.larger ⊆ L.complexDomain) (i : ι) (sign : Bool)
    (j : Fin m) {z : ℂ} (fringe : z ∈ ((A.test i).geometry.room sign j).fringe) (lift : PathLift Tag k) :
    Nonempty (VectorRepresentativeAt (G.graph.atDepth sign (Fin.last m)) lift ((A.test i).input z)) := by
  have atlas : G.graph.atDepth sign (Fin.last m) = terminalImplicitAtlas (PathLift Tag k) L := recordedGraph_terminal sign
  rw [atlas]
  refine ⟨terminalImplicitAtlas.representative L lift ?_⟩
  have range := (A.test i).room_ordinary_range fringe.1
  have ordinary : (fun a => (A.test i).input z (Fin.castAdd k a)) = (A.test i).ordinary.value z := by
    funext a
    simp only [PacketTest.input, Fin.append_left]
  rw [ordinary]
  exact inside range.2

/-- The differentiated root seams on the owning fringes: the seventh clause of the comparison contract.
Source: `04-calculus.tex:923–925,971–996`. -/
theorem Family.seamClause_withScale (fam : G.Family A) (fit : G.InBox Q V)
    (sheets : FamilySheets G.branch W.chart G.room G.wide G.centre G.old G.tag V A weight G.sidePower N broad M ρ broadRadius C p)
    (words : ∀ word ∈ Q.derivatives, word.length ≤ M)
    (limit : ∀ t ∈ Q.ordinary.larger, t ∈ L.complexDomain ∧
      L.complexInput t ∈ ball (Blueprint.complexify (Fin.append b u)) ρ) :
    ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i sign (j : Fin m) z,
      z ∈ ((A.test i).geometry.room sign j).fringe → ChartTarget S.context.freeDomain A far i z →
      (∀ h : j.val + 1 < m,
        Nonempty (VectorRepresentativeAt (G.graph.atDepth sign (⟨j.val + 1, h⟩ : Fin m).castSucc)
          (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign ⟨j.val + 1, h⟩) ((A.test i).input z))) ∧
      ∀ word ∈ Q.derivatives,
        ∀ (rep : VectorRepresentativeAt (G.graph.atDepth sign j.castSucc)
          (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ((A.test i).input z)) (l : Fin q),
        ∃ (t : Tag) (logarithm : RepresentativeAt (S.context.logarithm sign j j) t
            (ordinaryGraphInput ((A.test i).input z) rep.value)),
          S.context.primitiveLift t =
            G.graph.primitiveLift (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ∧
          (j = S.context.firstBand →
            t = G.graph.erase (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j)) ∧
          let error := C * Real.exp (-p * (Complex.exp logarithm.value).re)
          (∀ (h : j.val + 1 < m)
              (rep' : VectorRepresentativeAt (G.graph.atDepth sign (⟨j.val + 1, h⟩ : Fin m).castSucc)
                (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign ⟨j.val + 1, h⟩) ((A.test i).input z)),
            ‖complexIndependentJet word (fun y => sheetCoordinate rep l y - sheetCoordinate rep' l y)
                ((A.test i).input z)‖ ≤ error) ∧
          (j.val + 1 = m →
            ‖complexIndependentJet word (fun y => sheetCoordinate rep l y - terminalCoordinate G.graph l y)
                ((A.test i).input z)‖ ≤ error) ∧
          0 ≤ (Complex.exp logarithm.value).re := by
  obtain ⟨far₁, common₁, points⟩ := fam.exists_points fit
  obtain ⟨far₂, common₂, root⟩ := sheets.root
  obtain ⟨far₃, common₃, bounds⟩ := sheets.bounds 0 1 one_pos
  refine ⟨⟨far₁.comparisons ++ (far₂.comparisons ++ far₃.comparisons)⟩, common₁.append (common₂.append common₃),
    fun i sign j z fringe target => ?_⟩
  let T := A.test i
  have ready := target.1.2.2
  have ready₁ : far₁.Ready T.path z.re := fun e he => ready e (List.mem_append_left _ he)
  have ready₂ : far₂.Ready T.path z.re := fun e he => ready e (List.mem_append_right _ (List.mem_append_left _ he))
  have ready₃ : far₃.Ready T.path z.re := fun e he => ready e (List.mem_append_right _ (List.mem_append_right _ he))
  have range : Blueprint.complexify (T.ordinary.real_reference z.re) ∈ Q.ordinary.larger := target.2.1
  have usable : z ∈ usablePacketBand T sign j := ⟨fringe.1, fringe.2.2⟩
  have high : (T.geometry.room sign j).good z.re - (T.geometry.room sign j).collarWidth z.re < signedHeight sign z :=
    fringe.2.1
  have upward : 0 < signedHeight sign z := by
    have h := (T.geometry.room sign j).collar_small z.re fringe.1.1
    linarith [h.1, h.2]
  have pointR := points far₂ i sign j z usable upward ready₁ ready₂ range
  have point := points far₃ i sign j z usable upward ready₁ ready₃ range
  refine ⟨fun h => ?_, fun word mem rep l => ?_⟩
  · have next := usablePacketBand_next T usable high h
    obtain ⟨_, _, sheet, recorded, _⟩ := root i sign ⟨j.val + 1, h⟩ z
      (points far₂ i sign _ z next upward ready₁ ready₂ range)
    obtain ⟨rep, _⟩ := recordedGraph_representative (unique := G.scheme.unique) (R := G.actual) (B := G.branch) (L := L)
      (products := G.products) (real := G.real) sheet recorded
    exact ⟨rep⟩
  · obtain ⟨sheet, recorded, value⟩ := recordedGraph_selected (unique := G.scheme.unique) (R := G.actual)
      (B := G.branch) (L := L) (products := G.products) (real := G.real) rep
    obtain ⟨f, _, _⟩ := (recorded.kept _ sheet.contains).2
    have valueAt : rep.value = sheet.graph (T.input z) := congrFun value (T.input z)
    have moved : ∃ f' : RepresentativeAt (S.context.logarithm sign j j) (G.old T.path.freeLog sign j)
        (ordinaryGraphInput (T.input z) rep.value), f'.value = (f j).value := by
      have move : ∀ {x : ComplexSpace q}, sheet.graph (T.input z) = x →
          ∃ f' : RepresentativeAt (S.context.logarithm sign j j) (G.old T.path.freeLog sign j)
            (ordinaryGraphInput (T.input z) x), f'.value = (f j).value := by
        rintro _ rfl
        exact ⟨f j, rfl⟩
      exact move valueAt.symm
    obtain ⟨f', same⟩ := moved
    have seam := (bounds i sign j z point sheet recorded).2 high (f j)
    refine ⟨G.old T.path.freeLog sign j, f', rfl, fun _ => rfl, ?_, ?_, by rw [same]; exact seam.2.2 l⟩
    · intro h rep'
      obtain ⟨sheet', recorded', value'⟩ := recordedGraph_selected (unique := G.scheme.unique) (R := G.actual)
        (B := G.branch) (L := L) (products := G.products) (real := G.real) rep'
      have bound := (seam.1 h sheet' recorded' word (words word mem)).trans (min_le_left _ _)
      let O := sheet.domain ∩ sheet'.domain
      have openO : IsOpen O := sheet.domain_open.inter sheet'.domain_open
      rw [← complexVectorJet_sub openO (sheet.graph_smooth.mono inter_subset_left)
        (sheet'.graph_smooth.mono inter_subset_right) word ⟨sheet.contains, sheet'.contains⟩] at bound
      have form : (fun y => sheetCoordinate rep l y - sheetCoordinate rep' l y) =
          fun y => (sheet.graph y - sheet'.graph y) l := by
        funext y
        exact congrArg₂ (· - ·) (congrFun (congrFun value y) l) (congrFun (congrFun value' y) l)
      rw [form, same]
      exact (norm_le_pi_norm (complexVectorJet word (fun y => sheet.graph y - sheet'.graph y) (T.input z)) l).trans bound
    · intro top
      have box := T.room_ordinary_range fringe.1
      have ordinary : (fun a => T.input z (Fin.castAdd k a)) = T.ordinary.value z := by
        funext a
        simp only [PacketTest.input, Fin.append_left]
      have inside : (fun a => T.input z (Fin.castAdd k a)) ∈ L.complexDomain := by
        rw [ordinary]
        exact (limit _ box.2).1
      let project : ComplexSpace (n + k) →L[ℂ] ComplexSpace n :=
        ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd k i)
      have near : ∀ᶠ w in 𝓝 (T.input z), limitField P (ordinaryGraphInput w (limitRoot k L w)) = 0 := by
        filter_upwards [project.continuous.continuousAt.eventually (L.complex_open.mem_nhds inside)] with w hw
        exact limitRoot_zero L hw
      have bound := seam.2.1 top (limitRoot k L) (limitRoot_smooth L inside) near (by
        rw [limitRoot_input, ordinary]
        exact (limit _ box.2).2) word (words word mem)
      let O := sheet.domain ∩ project ⁻¹' L.complexDomain
      have openO : IsOpen O := sheet.domain_open.inter (L.complex_open.preimage project.continuous)
      rw [← complexVectorJet_sub openO (sheet.graph_smooth.mono inter_subset_left)
        (fun w hw => (limitRoot_smooth L hw.2).contDiffWithinAt) word ⟨sheet.contains, inside⟩] at bound
      have form : (fun y => sheetCoordinate rep l y - terminalCoordinate G.graph l y) =
          fun y => (sheet.graph y - limitRoot k L y) l := by
        funext y
        exact congrArg₂ (· - ·) (congrFun (congrFun value y) l) rfl
      rw [form, same]
      exact (norm_le_pi_norm (complexVectorJet word (fun y => sheet.graph y - limitRoot k L y) (T.input z)) l).trans bound

/-- The differentiated root seams on the owning fringes: the seventh clause of the comparison contract.
Source: `04-calculus.tex:923–925,971–996`. -/
theorem Family.seamClause (fam : G.Family A) (fit : G.InBox Q V)
    (sheets : FamilySheets G.branch W.chart G.room G.wide G.centre G.old G.tag V A weight G.sidePower N broad M ρ broadRadius C p)
    (words : ∀ word ∈ Q.derivatives, word.length ≤ M)
    (limit : ∀ t ∈ Q.ordinary.larger, t ∈ L.complexDomain ∧
      L.complexInput t ∈ ball (Blueprint.complexify (Fin.append b u)) ρ) :
    ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i sign (j : Fin m) z,
      z ∈ ((A.test i).geometry.room sign j).fringe → ChartTarget S.context.freeDomain A far i z →
      (∀ h : j.val + 1 < m,
        Nonempty (VectorRepresentativeAt (G.graph.atDepth sign (⟨j.val + 1, h⟩ : Fin m).castSucc)
          (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign ⟨j.val + 1, h⟩) ((A.test i).input z))) ∧
      ∀ word ∈ Q.derivatives,
        ∀ (rep : VectorRepresentativeAt (G.graph.atDepth sign j.castSucc)
          (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ((A.test i).input z)) (l : Fin q),
        ∃ (t : Tag) (logarithm : RepresentativeAt (S.context.logarithm sign j j) t
            (ordinaryGraphInput ((A.test i).input z) rep.value)),
          S.context.primitiveLift t =
            G.graph.primitiveLift (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ∧
          (j = S.context.firstBand →
            t = G.graph.erase (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j)) ∧
          let error := C * Real.exp (-p * (Complex.exp logarithm.value).re)
          (∀ (h : j.val + 1 < m)
              (rep' : VectorRepresentativeAt (G.graph.atDepth sign (⟨j.val + 1, h⟩ : Fin m).castSucc)
                (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign ⟨j.val + 1, h⟩) ((A.test i).input z)),
            ‖complexIndependentJet word (fun y => sheetCoordinate rep l y - sheetCoordinate rep' l y)
                ((A.test i).input z)‖ ≤ error) ∧
          (j.val + 1 = m →
            ‖complexIndependentJet word (fun y => sheetCoordinate rep l y - terminalCoordinate G.graph l y)
                ((A.test i).input z)‖ ≤ error) := by
  obtain ⟨far, farOk, atPoint⟩ := fam.seamClause_withScale fit sheets words limit
  refine ⟨far, farOk, fun i sign j z fringe target => ?_⟩
  obtain ⟨next, bounds⟩ := atPoint i sign j z fringe target
  refine ⟨next, fun word belongs rep l => ?_⟩
  obtain ⟨t, logarithm, lift, first, band, terminal, _⟩ := bounds word belongs rep l
  exact ⟨t, logarithm, lift, first, band, terminal⟩

end SheetGraph

#print axioms recordedGraph_terminal
#print axioms SheetGraph.terminalClause
#print axioms SheetGraph.Family.seamClause_withScale
#print axioms SheetGraph.Family.seamClause

end Hilbert16.CleanRoom
