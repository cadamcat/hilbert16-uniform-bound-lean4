import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CanonicalFlagSeed
import Hilbert16.CleanRoom.Calculus.CanonicalNativeChartTest
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ClockMixedWeights
import Hilbert16.CleanRoom.Calculus.ComparisonStripBackgrounds
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.GraphFrameTrials
import Hilbert16.CleanRoom.Calculus.InitialSlowBackgrounds
import Hilbert16.CleanRoom.Calculus.JetStrips
import Hilbert16.CleanRoom.Calculus.RealNeighbourhoods
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideBranchRays
import Hilbert16.CleanRoom.Calculus.WideReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # Real background bounds on anchor-window trials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.ImplicitRoots Hilbert16.TerminalModels
open scoped Topology ContDiff

/-- Uniform real-background bounds for controlled strips whose positive jets are
small on fixed windows about the reference path anchors.
Source: `02-flags.tex:352–364,735–772`, `04-calculus.tex:48–57,663–694`. -/
def JointGrowth.WindowBackgroundsIn {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (K : PacketCore Tag F n b) (near : Set (ComplexSpace n)) (J : ℕ) : Prop :=
  ∃ jets : ℕ, ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
    (A : ControlledPacketTests F b₁ R₁ ι), jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder →
    (∀ i, TunedFreeRules (A.test i).path) →
    ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near →
      (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) →
      O.SlowAbout (fun i => (A.test i).path.anchor) O.start →
      ∃ (M : ℝ) (H : RateThreshold m), 0 < M ∧ CommonFar A H ∧
        ∀ i (lower t : ℝ), lower < t → (A.test i).workingAnchor - R₁.backstep ≤ lower →
          O.start i ≤ lower → FreeRay K (A.test i).path lower → H.Ready (A.test i).path t →
          ∀ l a, a ≤ J → |iteratedDeriv a (fun s : ℝ => K.realBackgroundFunction
            (freePathInput (A.test i).path (O.reference i) s) l) t| ≤ M

section Initial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Bounds on an initial chart follow from the common compact range and
holomorphy of its strips.
Source: `02-flags.tex:352–364`, `04-calculus.tex:48–57`. -/
theorem RootFrame.windowBackgrounds_inOneRoom {C : RealFlagCoordinates F n b} {K : PacketCore Tag F n b}
    (h : RootFrame C K) :
    ∃ near : Set (ComplexSpace n), RealNeighbourhood K near ∧ ∀ J, JointGrowth.WindowBackgroundsIn K near J := by
  have tag := h.1
  subst tag
  obtain ⟨E, _, values⟩ := RootFrame.canonicalFrame h
  have own := realPart_neighbourhood K.ordinaryDomain_open K.ordinary_contains
  have room : RealNeighbourhood K (E.domain ∩ {z : ComplexSpace n | (fun j => (z j).re) ∈ K.ordinaryDomain}) :=
    ⟨E.domain_open.inter own.1, ⟨E.ball_domain b (mem_ball_self E.radius_positive), own.2.1⟩, fun x hx => own.2.2 x hx.2⟩
  refine ⟨_, room, fun J => ⟨0, ?_⟩⟩
  intro n₁ b₁ R₁ ι A _ _ _ O box compact fit range _
  obtain ⟨M, positive, controls⟩ := FlagChartExtension.controlledBackgrounds_on_strip E J O.width_positive compact
    (fit.trans inter_subset_left)
  refine ⟨M, ⟨[]⟩, positive, fun e he => absurd he List.not_mem_nil, ?_⟩
  intro i lower t before _ _ ray _ r a low
  obtain ⟨B, domain, _, reference, bound⟩ := controls (O.value i) (O.holomorphic i) (range i) r
  have jet := B.real_jet_bound a (low.trans (Nat.le_succ J)) t ⟨0, by
    rw [domain]
    change |((t : ℂ) + Complex.I * ((0 : ℝ) : ℂ)).im| < O.width / 2
    simpa using half_pos O.width_positive⟩
  have germ : (fun s : ℝ => ((K.realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) r : ℝ) : ℂ))
      =ᶠ[𝓝 t] B.reference := by
    filter_upwards [eventually_gt_nhds before] with s past
    rw [reference, values _ (freePathInput_mem room fit range ray i past) r]
    change _ = E.background (O.value i (s : ℂ)) r
    rw [O.real_value]
    congr 1
    funext j
    simp only [freePathInput, Fin.append_left]
  have turn : realJet a (fun s : ℝ => ((K.realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) r : ℝ) : ℂ)) t =
      ((iteratedDeriv a (fun s : ℝ => K.realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) r) t : ℝ) : ℂ) :=
    congrFun (Hilbert16.ImplicitRoots.realJet_ofReal a _) t
  have move : realJet a (fun s : ℝ => ((K.realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) r : ℝ) : ℂ)) t =
      realJet a B.reference t := by
    simp only [realJet, ← iteratedDeriv_eq_iterate]
    exact germ.iteratedDeriv_eq a
  rw [← move, turn, Complex.norm_real] at jet
  exact jet.trans bound

#print axioms RootFrame.windowBackgrounds_inOneRoom

end Initial

namespace CoreSquare

variable {Tag Lift T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- The real-background bound passes through the solved chart. The
auxiliary graph tests need small jets only on the original anchor windows.
Source: `04-calculus.tex:48–57,663–694,795–855,943–967`. -/
theorem windowBackground_at (S : CoreSquare P) (room : CoreRoom S) (B : RealOrdinaryBranch room.problem)
    (Z : PacketCore Lift F n b) (source : Z.realDomain ⊆ room.problem.sourceDomain)
    (freeInside : Z.freeDomain ⊆ S.context.freeDomain)
    (backgrounds : ∀ x ∈ Z.realDomain, Z.realBackgroundFunction x =
      S.context.realBackgroundFunction (realOrdinaryGraphInput x (B.value x))) (J : ℕ)
    {near₂ : Set (ComplexSpace (n + q))} (slow : JointGrowth.WindowBackgroundsIn S.context near₂ J)
    {box₂ : Set (ComplexSpace (n + q))} {N : Set (Space (n + q))} (compact₂ : IsCompact box₂) (fit₂ : box₂ ⊆ near₂)
    (strips : JetStripsIn (Fin.append b u) box₂ N)
    {ρ : ℝ} (radius : 0 < ρ) (ρFit : ball (Fin.append b u) ρ ⊆ N) {near₁ : Set (ComplexSpace n)} {jets₁ : ℕ}
    (branch : BranchRayJetsIn S room B J near₁ jets₁ ρ) {near : Set (ComplexSpace n)}
    (nearRoom : RealNeighbourhood Z near) (inBranch : near ⊆ near₁) (inBall : near ⊆ ball (Blueprint.complexify b) ρ) :
    JointGrowth.WindowBackgroundsIn Z near J := by
  classical
  obtain ⟨jets₂, slowly⟩ := slow
  refine ⟨max jets₁ jets₂, ?_⟩
  intro n₁ b₁ R₁ ι A jetOrder taylorOrder tuned O box compact fit range flat
  obtain ⟨K, far, positive, common, estimates⟩ := branch A ((le_max_left _ _).trans jetOrder)
    ((le_max_left _ _).trans taylorOrder) tuned O box compact (fit.trans inBranch) range flat
  let κ := {p : ι × ℝ × ℝ // p.2.1 < p.2.2 ∧ (A.test p.1).workingAnchor - R₁.backstep ≤ p.2.1 ∧
    O.start p.1 ≤ p.2.1 ∧ FreeRay Z (A.test p.1).path p.2.1 ∧ far.Ready (A.test p.1).path p.2.2}
  let input (a : κ) : ℝ → Space (n + k) := freePathInput (A.test a.1.1).path (O.reference a.1.1)
  let composite (a : κ) (s : ℝ) : Space (n + q) := Fin.append (O.reference a.1.1 s) (B.value (input a s))
  have real (a : κ) {s : ℝ} (past : a.1.2.1 < s) : input a s ∈ Z.realDomain :=
    freePathInput_mem nearRoom fit range a.2.2.2.2.1 a.1.1 past
  have estimate (a : κ) := estimates a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2.1 a.2.2.2.1
    (fun s hs => freeInside (a.2.2.2.2.1 s hs)) a.2.2.2.2.2 (source (real a a.2.1))
  let v (a : κ) (e : ℕ) : Space (n + q) := fun j => iteratedDeriv e (fun s => composite a s j) a.1.2.2
  have read (a : κ) (e : ℕ) (j : Fin (n + q)) :
      realJet e (fun s => (composite a s j : ℂ)) a.1.2.2 = (v a e j : ℂ) :=
    congrFun (Hilbert16.ImplicitRoots.realJet_ofReal e _) a.1.2.2
  -- the jets of the composite are paid by those of the test and the clock
  have paid (a : κ) {η : ℝ} (nonneg : 0 ≤ η)
      (ordinary : ∀ l e, 1 ≤ e → e ≤ J → ‖realJet e (fun s => (O.reference a.1.1 s l : ℂ)) a.1.2.2‖ ≤ η)
      {e : ℕ} (low : 0 < e) (high : e ≤ J) : ‖v a e‖ ≤ η + K * (η + Real.exp (-Real.exp a.1.2.2)) := by
    have rest : 0 ≤ K * (η + Real.exp (-Real.exp a.1.2.2)) := by positivity
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    have h : ‖realJet e (fun s => (composite a s j : ℂ)) a.1.2.2‖ ≤ η + K * (η + Real.exp (-Real.exp a.1.2.2)) := by
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · simpa only [composite, Fin.append_left] using (ordinary l e low high).trans (le_add_of_nonneg_right rest)
      · simpa only [composite, Fin.append_right] using
          ((estimate a).2 η nonneg ordinary e low high l).trans (le_add_of_nonneg_left nonneg)
    rwa [read, Complex.norm_real] at h
  let size := O.totalBound J
  have sized : 0 < size := O.totalBound_positive J
  obtain ⟨back₂, backPositive, serve⟩ := strips J (size + K * (size + 1)) (by positivity)
  have value (a : κ) : v a 0 ∈ N := by
    have zero : v a 0 = composite a a.1.2.2 := by funext j; simp only [v, iteratedDeriv_zero]
    rw [zero]
    have hit := inBall (fit (range a.1.1 (O.onStrip a.1.2.2)))
    rw [O.real_value] at hit
    refine ρFit (mem_ball_iff_norm.mpr ((pi_norm_lt_iff radius).mpr fun j => ?_))
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · have h := (norm_le_pi_norm _ l).trans_lt (mem_ball_iff_norm.mp hit)
      have same : ((fun j => (O.reference a.1.1 a.1.2.2 j : ℂ)) - Blueprint.complexify b) l =
          (((O.reference a.1.1 a.1.2.2 l - b l : ℝ)) : ℂ) := by simp [Blueprint.complexify]
      rw [same, Complex.norm_real] at h
      simpa only [Pi.sub_apply, composite, Fin.append_left] using h
    · simpa only [Pi.sub_apply, composite, Fin.append_right] using
        (norm_le_pi_norm _ l).trans_lt (estimate a).1
  obtain ⟨O₂, range₂, jets, started, flat₂, -⟩ := serve κ (fun a => a.1.2.2) v value fun a e low high => by
    refine (paid a sized.le (fun l e _ high => O.jet_le_total a.1.1 l high _) low high).trans ?_
    have clock : Real.exp (-Real.exp a.1.2.2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le)
    have := mul_le_mul_of_nonneg_left (show size + Real.exp (-Real.exp a.1.2.2) ≤ size + 1 by linarith) positive.le
    linarith
  have slow₂ := flat₂ (fun a => (A.test a.1.1).path.anchor) (fun L => by
    obtain ⟨small, window⟩ := flat.window J L
    refine ⟨{
      value := fun s => small.value s + K * (mixedClockModulus small).value s
      nonnegative := fun s => add_nonneg (small.nonnegative s)
        (mul_nonneg positive.le ((mixedClockModulus small).nonnegative s))
      tends_zero := by
        simpa only [mul_zero, add_zero] using
          small.tends_zero.add ((mixedClockModulus small).tends_zero.const_mul K) }, fun a close e low high => ?_⟩
    exact paid a (small.nonnegative _) (fun l e low high => window a.1.1 l e (by omega) high a.1.2.2
      (a.2.2.2.1.trans a.2.1.le) close) low high)
  obtain ⟨M, H, mPositive, common₂, bound⟩ := slowly (A.reindex fun a : κ => a.1.1)
    ((le_max_right _ _).trans jetOrder) ((le_max_right _ _).trans taylorOrder) (fun a => tuned a.1.1) O₂ box₂
    compact₂ fit₂ range₂ slow₂
  refine ⟨M, ⟨far.comparisons ++ H.comparisons⟩, mPositive, common.append common₂, ?_⟩
  intro i lower t before cut start ray ready l e low
  obtain ⟨readyFar, readyH⟩ := (RateThreshold.ready_append far H).mp ready
  let a : κ := ⟨(i, lower, t), before, cut, start, ray, readyFar⟩
  have old := bound a (max lower (t - back₂)) t (max_lt before (by linarith)) (cut.trans (le_max_left _ _))
    ((started a).le.trans (le_max_right _ _)) (fun s hs => freeInside (ray s ((le_max_left _ _).trans_lt hs)))
    readyH l e low
  -- the two inputs of the old chart have the same finite jets
  have past : (A.test i).workingAnchor - R₁.backstep < t := cut.trans_lt before
  have here := source (real a before)
  have own (x : ℝ → Space n) (smooth : ContDiffAt ℝ J x t) : ContDiffAt ℝ J (freePathInput (A.test i).path x) t :=
    freePathInput_contDiffAt (A.test i) S.context.firstBand S.context.firstBand_zero past smooth
  have branchSmooth : ContDiffAt ℝ J (fun s => B.value (input a s)) t :=
    (B.analytic _ here).contDiffAt.comp t (own _ (O.reference_contDiffAt i J t))
  have compositeSmooth : ContDiffAt ℝ J (composite a) t := by
    refine contDiffAt_pi.mpr fun j => ?_
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simpa only [composite, Fin.append_left] using (contDiffAt_pi.mp (O.reference_contDiffAt i J t)) l
    · simpa only [composite, Fin.append_right] using (contDiffAt_pi.mp branchSmooth) l
  have curves (r : ℕ) (hr : r ≤ J) (j : Fin ((n + q) + k)) :
      realJet r (fun s => (freePathInput (A.test i).path (composite a) s j : ℂ)) t =
        realJet r (fun s => (freePathInput (A.test i).path (O₂.reference a) s j : ℂ)) t := by
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp only [freePathInput, Fin.append_left]
      exact (read a r l).trans (jets a r hr l).symm
    · simp only [freePathInput, Fin.append_right]
  have position : freePathInput (A.test i).path (composite a) t ∈ S.context.realDomain := by
    have h := room.context_room (input a t) here (B.value (input a t)) (room.root_room B here)
    rwa [← freePathInput_graph] at h
  let L : Space m →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj l)
  have compare := realJet_comp_eq (g := fun x => L (S.context.realBackgroundFunction x))
    (freePathInput_contDiffAt (A.test i) S.context.firstBand S.context.firstBand_zero past compositeSmooth)
    (freePathInput_contDiffAt (A.test i) S.context.firstBand S.context.firstBand_zero past
      (O₂.reference_contDiffAt a J t))
    (L.contDiff.comp_contDiffAt _ (S.context.realBackground_analytic _ position).contDiffAt) curves e low
  have germ : (fun s => Z.realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) l) =ᶠ[𝓝 t]
      fun s => S.context.realBackgroundFunction (freePathInput (A.test i).path (composite a) s) l := by
    filter_upwards [eventually_gt_nhds before] with s late
    rw [backgrounds _ (real a late)]
    exact congrArg (fun x => S.context.realBackgroundFunction x l)
      (freePathInput_graph (A.test i).path (O.reference i) B.value s).symm
  have turn (f : ℝ → ℝ) : realJet e (fun s => (f s : ℂ)) t = ((iteratedDeriv e f t : ℝ) : ℂ) :=
    congrFun (Hilbert16.ImplicitRoots.realJet_ofReal e f) t
  change realJet e (fun s => (S.context.realBackgroundFunction (freePathInput (A.test i).path (composite a) s) l : ℂ)) t =
    realJet e (fun s => (S.context.realBackgroundFunction (freePathInput (A.test i).path (O₂.reference a) s) l : ℂ)) t
    at compare
  rw [turn, turn] at compare
  rw [germ.iteratedDeriv_eq e, Complex.ofReal_injective compare]
  exact old

/-- At the requested jet order the solved frame has bounded real
backgrounds on some ordinary neighbourhood. The reference tests keep
their small-jet windows about the original path anchors.
Source: `04-calculus.tex:48–57,663–694,795–855,943–967`. -/
theorem windowBackgrounds_of_branch (S : CoreSquare P) (points : S.PointReads)
    {near₂ : Set (ComplexSpace (n + q))} (room₂ : RealNeighbourhood S.context near₂)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom S) (B : RealOrdinaryBranch room.problem)
    (Z : PacketCore Lift F n b) (source : Z.realDomain ⊆ room.problem.sourceDomain)
    (freeInside : Z.freeDomain ⊆ S.context.freeDomain)
    (backgrounds : ∀ x ∈ Z.realDomain, Z.realBackgroundFunction x =
      S.context.realBackgroundFunction (realOrdinaryGraphInput x (B.value x))) (J : ℕ)
    (old : JointGrowth.WindowBackgroundsIn S.context near₂ J) :
    ∃ near : Set (ComplexSpace n), RealNeighbourhood Z near ∧ JointGrowth.WindowBackgroundsIn Z near J := by
  obtain ⟨box₂, N, compact₂, fit₂, openN, inN, strips⟩ :=
    exists_jetStrips (Fin.append b u) room₂.opened room₂.contains
  obtain ⟨ρ, radius, ρFit⟩ := Metric.isOpen_iff.mp openN _ inN
  obtain ⟨near₁, jets₁, open₁, in₁, branch⟩ := branchRayJets S points anchors room B J radius
  have ordinary := realPart_neighbourhood Z.ordinaryDomain_open Z.ordinary_contains
  let near := near₁ ∩ (ball (Blueprint.complexify b) ρ ∩ {z : ComplexSpace n | (fun j => (z j).re) ∈ Z.ordinaryDomain})
  have nearRoom : RealNeighbourhood Z near := ⟨open₁.inter (isOpen_ball.inter ordinary.1),
    ⟨in₁, mem_ball_self radius, ordinary.2.1⟩, fun x hx => ordinary.2.2 x hx.2.2⟩
  exact ⟨near, nearRoom, windowBackground_at S room B Z source freeInside backgrounds J old
    compact₂ fit₂ strips radius ρFit branch nearRoom inter_subset_left fun _ hx => hx.2.1⟩

#print axioms windowBackground_at
#print axioms windowBackgrounds_of_branch

end CoreSquare
end Hilbert16.CleanRoom
