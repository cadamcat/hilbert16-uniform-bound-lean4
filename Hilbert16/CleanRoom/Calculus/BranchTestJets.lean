import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchOneRoom
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarRay
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.GraphFrameTrials
import Hilbert16.CleanRoom.Calculus.JetStrips
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideBranchRays
import Hilbert16.CleanRoom.Calculus.WideReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # The branch of a wide square along the tests of a family

At the far columns of a tuned family the real branch lies near the limiting root, and its positive jets are paid
by those of the ordinary tests and by the smallest clock. The free ray and the auxiliary strips are found from
the column alone.
Source: `04-calculus.tex:46–77,540–605,675–687,839–869,943–967`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- After the cut the real point of a column lies in the domain of its ordinary test. -/
theorem PacketTest.real_mem_domain {R : PacketRequest m n k b} (T : PacketTest F n b R) {t : ℝ}
    (cut : T.workingAnchor - R.backstep < t) : (t : ℂ) ∈ T.ordinary.domain := by
  have positive : 0 < m := T.path.smallestNode.pos
  exact (T.room_ordinary_range (T.root_ray_of_cut_lt ⟨0, positive⟩ rfl true cut)).1

/-- The jets of the branch along the real rays of a tuned family through real points of `N`, to the order `d`, after
the order `jets` of the family. Source: `04-calculus.tex:46–77,663–709,795–869`. -/
def CoreSquare.BranchTestJetsIn (S : CoreSquare P) (room : CoreRoom S) (B : RealOrdinaryBranch room.problem) (d : ℕ)
    (N : Set (Space n)) (jets : ℕ) (ρ : ℝ) : Prop :=
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
        jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
        ∃ (K : ℝ) (far : RateThreshold m), 0 < K ∧ CommonFar A far ∧
          ∀ i t, (A.test i).workingAnchor - R.backstep < t → far.Ready (A.test i).path t →
            (A.test i).ordinary.real_reference t ∈ N →
            packetRealSourcePath (A.test i) t ∈ room.problem.sourceDomain →
            ‖B.value (packetRealSourcePath (A.test i) t) - u‖ < ρ ∧
            ∀ η : ℝ, 0 ≤ η →
              (∀ l a, 1 ≤ a → a ≤ d → ‖realJet a (fun s => ((A.test i).ordinary.real_reference s l : ℂ)) t‖ ≤ η) →
              ∀ a, 0 < a → a ≤ d → ∀ l,
                ‖realJet a (fun s => (B.value (packetRealSourcePath (A.test i) s) l : ℂ)) t‖ ≤
                  K * (η + Real.exp (-Real.exp t))

/-- The branch of a square over a far region and its jets along the tests of a tuned family.
Source: `04-calculus.tex:46–77,540–605,675–687,839–869,943–967`. -/
theorem CoreSquare.branchTestJets_at {S : CoreSquare P} (anchors : PacketRegimeWitness C₀)
    {level : ℝ} (nonneg : 0 ≤ level) (region : farFree F level ⊆ S.context.freeDomain) (room : CoreRoom S)
    (B : RealOrdinaryBranch room.problem) (d : ℕ) {ρ : ℝ} {near : Set (ComplexSpace n)} {jets₁ : ℕ}
    (branch : BranchRayJetsIn S room B d near jets₁ ρ) {box : Set (ComplexSpace n)} {N : Set (Space n)}
    (compact : IsCompact box) (fit : box ⊆ near) (strips : JetStripsIn b box N) :
    ∃ jets : ℕ,
      S.BranchTestJetsIn room B d N jets ρ := by
  refine ⟨max jets₁ d, fun {R ι} A jetOrder taylorOrder tuned => ?_⟩
  obtain ⟨H₁, common₁, rays⟩ := controlledFamily_farRay anchors.flag_saturated A tuned nonneg
  have low₁ : d ≤ R.jetOrder := (le_max_right _ _).trans jetOrder
  obtain ⟨back, back0, serve⟩ := strips d A.commonBound A.commonBound_positive
  let κ := {p : ι × ℝ // (A.test p.1).workingAnchor - R.backstep < p.2 ∧ H₁.Ready (A.test p.1).path p.2 ∧
    (A.test p.1).ordinary.real_reference p.2 ∈ N}
  let v (a : κ) (e : ℕ) : Space n := fun j => iteratedDeriv e (fun s => (A.test a.1.1).ordinary.real_reference s j) a.1.2
  have read (a : κ) (e : ℕ) (j : Fin n) :
      realJet e (fun s => ((A.test a.1.1).ordinary.real_reference s j : ℂ)) a.1.2 = (v a e j : ℂ) :=
    congrFun (Hilbert16.ImplicitRoots.realJet_ofReal e _) a.1.2
  have dom (a : κ) : ((a.1.2 : ℝ) : ℂ) ∈ (A.test a.1.1).ordinary.domain := PacketTest.real_mem_domain _ a.2.1
  obtain ⟨O, range, same, started, flat, -⟩ := serve κ (fun a => a.1.2) v
    (fun a => by
      have zero : v a 0 = (A.test a.1.1).ordinary.real_reference a.1.2 := by
        funext j
        simp only [v, iteratedDeriv_zero]
      rw [zero]
      exact a.2.2.2)
    (fun a e _ high => (pi_norm_le_iff_of_nonneg A.commonBound_positive.le).mpr fun j => by
      have h := A.ordinary_jet_bound a.1.1 j e (high.trans low₁) a.1.2 (dom a) a.2.1.le
      rwa [read, Complex.norm_real] at h)
  have slowO := flat (fun a => (A.test a.1.1).path.anchor) fun L => ⟨A.smallJets L, fun a near e low high =>
    (pi_norm_le_iff_of_nonneg ((A.smallJets L).nonnegative _)).mpr fun j => by
      have h := A.positive_jet_small L a.1.1 j e low (high.trans low₁) a.1.2 (dom a) a.2.1.le near
      rwa [read, Complex.norm_real] at h⟩
  obtain ⟨K, far, K0, common, estimate⟩ := branch (A.reindex fun a : κ => a.1.1) ((le_max_left _ _).trans jetOrder)
    ((le_max_left _ _).trans taylorOrder) (fun a => tuned a.1.1) O box compact fit range slowO
  refine ⟨K, ⟨H₁.comparisons ++ far.comparisons⟩, K0, common₁.append common, fun i t cut ready near source => ?_⟩
  obtain ⟨ready₁, ready₂⟩ := (RateThreshold.ready_append H₁ far).mp ready
  obtain ⟨lower, after, before, ray⟩ := rays i t cut ready₁
  let T := A.test i
  let a : κ := ⟨(i, t), cut, ready₁, near⟩
  have value : freePathInput T.path (O.reference a) t = packetRealSourcePath T t := by
    have h (j : Fin n) : O.reference a t j = T.ordinary.real_reference t j := by
      have h := same a 0 (Nat.zero_le _) j
      rw [← read] at h
      change ((O.reference a t j : ℝ) : ℂ) = ((T.ordinary.real_reference t j : ℝ) : ℂ) at h
      exact Complex.ofReal_injective h
    funext j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp only [freePathInput, packetRealSourcePath, Fin.append_left, h]
    · simp only [freePathInput, packetRealSourcePath, Fin.append_right]
  have result := estimate a (max lower (t - back)) t (max_lt before (by linarith)) (after.trans (le_max_left _ _))
    ((started a).le.trans (le_max_right _ _)) (fun s hs => region (ray s ((le_max_left _ _).trans_lt hs))) ready₂
    (by
      change freePathInput T.path (O.reference a) t ∈ _
      rw [value]
      exact source)
  change ‖B.value (freePathInput T.path (O.reference a) t) - u‖ < ρ ∧ _ at result
  rw [value] at result
  refine ⟨result.1, fun η nonneg ordinary e low high l => ?_⟩
  have paid := result.2 η nonneg (fun l e low high => by rw [same a e high l, ← read]; exact ordinary l e low high) e low high l
  -- the two inputs have the same finite jets
  have positive : 0 < m := T.path.smallestNode.pos
  have own : ContDiffAt ℝ d (packetRealSourcePath T) t :=
    (realTestPath_analyticAt_backstep T ⟨0, positive⟩ rfl cut).contDiffAt
  have other : ContDiffAt ℝ d (freePathInput T.path (O.reference a)) t :=
    freePathInput_contDiffAt T ⟨0, positive⟩ rfl cut (O.reference_contDiffAt a d t)
  let L : Space q →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj l)
  have outer : ContDiffAt ℝ d (fun x => L (B.value x)) (freePathInput T.path (O.reference a) t) := by
    rw [value]
    exact L.contDiff.contDiffAt.comp _ (B.analytic _ source).contDiffAt
  have compare := realJet_comp_eq other own outer (fun r hr j => by
    refine Fin.addCases (fun e => ?_) (fun e => ?_) j
    · simp only [freePathInput, packetRealSourcePath, Fin.append_left]
      exact (same a r hr e).trans (read a r e).symm
    · simp only [freePathInput, packetRealSourcePath, Fin.append_right]) e high
  change realJet e (fun s => (B.value (freePathInput T.path (O.reference a) s) l : ℂ)) t =
    realJet e (fun s => (B.value (packetRealSourcePath T s) l : ℂ)) t at compare
  rw [← compare]
  exact paid


/-- The jets of the branch along the real rays of a tuned family, for one order. -/
theorem CoreSquare.branchTestJets {S : CoreSquare P} (reads : S.RegionReads) (anchors : PacketRegimeWitness C₀)
    {level : ℝ} (nonneg : 0 ≤ level) (region : farFree F level ⊆ S.context.freeDomain) (room : CoreRoom S)
    (B : RealOrdinaryBranch room.problem) (d : ℕ) {ρ : ℝ} (radius : 0 < ρ) :
    ∃ (N : Set (Space n)) (jets : ℕ), IsOpen N ∧ b ∈ N ∧
      S.BranchTestJetsIn room B d N jets ρ := by
  obtain ⟨near, jets₁, opened, inside, branch⟩ := S.branchRayJets (reads.points anchors) anchors room B d radius
  obtain ⟨box, N, compact, fit, openN, inN, strips⟩ := exists_jetStrips b opened inside
  obtain ⟨jets, h⟩ := CoreSquare.branchTestJets_at anchors nonneg region room B d branch compact fit strips
  exact ⟨N, jets, openN, inN, h⟩

/-- Over a square read in one room up to each order, the jets of the branch along the real rays of a tuned family are
bounded, for each bound of the orders, in one neighbourhood for every order up to the bound.
Source: `04-calculus.tex:46–77,663–709,795–869`. -/
theorem CoreSquare.roomBranchTestJets {S : CoreSquare P} (reads : S.OneRoomReads) (anchors : PacketRegimeWitness C₀)
    {level : ℝ} (nonneg : 0 ≤ level) (region : farFree F level ⊆ S.context.freeDomain) (room : CoreRoom S)
    (B : RealOrdinaryBranch room.problem) {ρ : ℝ} (radius : 0 < ρ) :
    ∀ top : ℕ, ∃ N : Set (Space n), IsOpen N ∧ b ∈ N ∧ ∀ d ≤ top, ∃ jets : ℕ,
      S.BranchTestJetsIn room B d N jets ρ := by
  intro top
  obtain ⟨N₀, opened₀, inside₀, points⟩ := reads.points anchors top
  obtain ⟨κ₀, κ0, all⟩ := branchRayJets_at S anchors room B opened₀ inside₀ radius
  obtain ⟨box, N, compact, fit, openN, inN, strips⟩ :=
    exists_jetStrips b (isOpen_ball (x := Blueprint.complexify b) (ε := κ₀)) (mem_ball_self κ0)
  exact ⟨N, openN, inN, fun d le =>
    CoreSquare.branchTestJets_at anchors nonneg region room B d (all d 0 (points d le)) compact fit strips⟩

#print axioms CoreSquare.branchTestJets_at
#print axioms CoreSquare.branchTestJets
#print axioms CoreSquare.roomBranchTestJets

end Hilbert16.CleanRoom
