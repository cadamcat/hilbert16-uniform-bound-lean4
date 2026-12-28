import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.GraphFrameTrials
import Hilbert16.CleanRoom.Calculus.JetStrips
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # Trials through real columns
Source: `04-calculus.tex:40–77,675–687,695–709,795–812`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Real target curves with an earlier lower end on their selected free paths. -/
structure RealTargetData (D : PacketCore Tag F n b) (order : ℕ) (M : ℝ) (N : Set (Space n))
    {n₁ : ℕ} {b₁ : Space n₁} {R : PacketRequest m n₁ k b₁} {ι : Type}
    (A : ControlledPacketTests F b₁ R ι) (κ : Type) where
  member : κ → ι
  sign : κ → Bool
  time : κ → ℝ
  lower : κ → ℝ
  curve : κ → ℝ → Space n
  after : ∀ a, (A.test (member a)).workingAnchor - R.backstep ≤ lower a
  before : ∀ a, lower a < time a
  ray : ∀ a, FreeRay D (A.test (member a)).path (lower a)
  smooth : ∀ a, ContDiffAt ℝ order (curve a) (time a)
  value : ∀ a, curve a (time a) ∈ N
  jets : ∀ a e, 0 < e → e ≤ order → ∀ j, |iteratedDeriv e (fun t => curve a t j) (time a)| ≤ M
  background : ∀ a l e, e ≤ order →
    realJet e (fun t => (D.realBackgroundFunction (freePathInput (A.test (member a)).path (curve a) t) l : ℂ))
        (time a) =
      realJet e (fun t => ((A.test (member a)).path.referenceBackground t l : ℂ)) (time a)

/-- Prescribed real columns are attained by one family of strip trials.
On the earlier free ray, the trial background has the prescribed jets at
each column. -/
theorem exists_realTargetTrials (D : PacketCore Tag F n b) {near room : Set (ComplexSpace n)}
    (openNear : IsOpen near) (inNear : Blueprint.complexify b ∈ near)
    (openRoom : IsOpen room) (inRoom : Blueprint.complexify b ∈ room) :
    ∃ N : Set (Space n), IsOpen N ∧ b ∈ N ∧
      ∀ (order : ℕ) (M : ℝ), 0 < M →
        ∀ {n₁ : ℕ} {b₁ : Space n₁} {R : PacketRequest m n₁ k b₁} {ι κ : Type}
          {A : ControlledPacketTests F b₁ R ι} (T : RealTargetData D order M N A κ),
          (∃ μ : VanishingModulus, ∀ a e, 0 < e → e ≤ order → ∀ j,
            |iteratedDeriv e (fun t => T.curve a t j) (T.time a)| ≤ μ.value (T.time a)) →
          ∃ X : FrameTrials D near order (A.reindex T.member),
            X.box ⊆ room ∧ X.sign = T.sign ∧ X.band = (fun _ => D.firstBand) ∧
            X.point = (fun a => (T.time a : ℂ)) ∧ X.start = T.lower ∧
            (∀ start, X.tests.SlowAfter start) ∧
            (∀ a, X.tests.reference a (T.time a) = T.curve a (T.time a)) := by
  let real : Set (ComplexSpace n) := {x | (fun j => (x j).re) ∈ D.ordinaryDomain}
  have openReal : IsOpen real := D.ordinaryDomain_open.preimage
    (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j))
  obtain ⟨box, N, compact, fit, openN, inN, strips⟩ :=
    exists_jetStrips b (openNear.inter (openRoom.inter openReal))
      ⟨inNear, inRoom, by simpa [real, Blueprint.complexify] using D.ordinary_contains⟩
  refine ⟨N, openN, inN, fun order M positive n₁ b₁ R ι κ A T ⟨μ, small⟩ => ?_⟩
  let v (a : κ) (e : ℕ) : Space n := fun j => iteratedDeriv e (fun t => T.curve a t j) (T.time a)
  have zero (a : κ) : v a 0 = T.curve a (T.time a) := by
    funext j
    simp [v]
  obtain ⟨_, _, serve⟩ := strips order M positive
  obtain ⟨O₀, range, same, _, _, slowAll⟩ := serve κ T.time v
    (fun a => (zero a).symm ▸ T.value a)
    (fun a e pos high => (pi_norm_le_iff_of_nonneg positive.le).mpr fun j => T.jets a e pos high j)
  let O := O₀.withStart T.lower
  have slow (start : κ → ℝ) : O.SlowAfter start := slowAll
    ⟨μ, fun a e pos high => (pi_norm_le_iff_of_nonneg (μ.nonnegative _)).mpr fun j => small a e pos high j⟩ start
  have ordinary (a : κ) (t : ℝ) : O.reference a t ∈ D.ordinaryDomain := by
    have place := (fit (range a (O.onStrip t))).2.2
    change (fun j => (O.value a t j).re) ∈ D.ordinaryDomain at place
    rw [O.real_value a t] at place
    simpa only [Complex.ofReal_re] using place
  have inside (a : κ) (t : ℝ) (past : T.lower a < t) :
      freePathInput (A.test (T.member a)).path (O.reference a) t ∈ D.realDomain := by
    refine (D.real_domain_product _).mpr ⟨?_, ?_⟩
    · simpa only [freePathInput, Fin.append_left] using ordinary a t
    · simpa only [freePathInput, Fin.append_right] using T.ray a t past
  have past (a : κ) : (A.test (T.member a)).workingAnchor - R.backstep < T.time a :=
    (T.after a).trans_lt (T.before a)
  let X : FrameTrials D near order (A.reindex T.member) := {
    tests := O
    box := box
    box_compact := compact
    box_near := fit.trans inter_subset_left
    range := range
    sign := T.sign
    band := fun _ => D.firstBand
    point := fun a => (T.time a : ℂ)
    usable a := by
      let test := A.test (T.member a)
      have ray := test.root_ray_of_cut_lt D.firstBand D.firstBand_zero (T.sign a) (past a)
      exact ⟨ray, by
        let B := test.geometry.room (T.sign a) D.firstBand
        change signedHeight (T.sign a) (T.time a : ℂ) ≤ B.side (T.time a)
        have ready : B.start < T.time a := ray.1
        simp only [signedHeight, Complex.ofReal_im, mul_zero]
        linarith [(B.collar_small _ ready).1, B.collar_positive _ ready,
          B.side_positive _ ready, (B.ordered _ ready).2.1]⟩
    upward := fun a => by simp [signedHeight]
    start := T.lower
    start_before := fun a => by simpa only [Complex.ofReal_re] using T.before a
    start_after := T.after
    tests_started := fun _ => le_rfl
    slow := slow T.lower
    real_room := inside
    background_jets := by
      intro a l e he
      let test := A.test (T.member a)
      have target (d : ℕ) (hd : d ≤ order) (j : Fin (n + k)) :
          realJet d (fun t => (freePathInput test.path (O.reference a) t j : ℂ)) (T.time a) =
            realJet d (fun t => (freePathInput test.path (T.curve a) t j : ℂ)) (T.time a) := by
        refine Fin.addCases (fun f => ?_) (fun f => ?_) j
        · simp only [freePathInput, Fin.append_left]
          exact (same a d hd f).trans (congrFun (Hilbert16.ImplicitRoots.realJet_ofReal d _) (T.time a)).symm
        · simp only [freePathInput, Fin.append_right]
      let L : Space m →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj l)
      have outer : ContDiffAt ℝ order (fun x => L (D.realBackgroundFunction x))
          (freePathInput test.path (O.reference a) (T.time a)) :=
        L.contDiff.comp_contDiffAt _ (D.realBackground_analytic _ (inside a _ (T.before a))).contDiffAt
      have compare := realJet_comp_eq
        (freePathInput_contDiffAt test D.firstBand D.firstBand_zero (past a) (O.reference_contDiffAt a order _))
        (freePathInput_contDiffAt test D.firstBand D.firstBand_zero (past a) (T.smooth a)) outer target e he
      exact compare.trans (T.background a l e he) }
  refine ⟨X, fit.trans (inter_subset_right.trans inter_subset_left), rfl, rfl, rfl, rfl, slow, fun a => ?_⟩
  funext j
  have value := same a 0 (Nat.zero_le _) j
  change ((O.reference a (T.time a) j : ℝ) : ℂ) = _ at value
  rw [Complex.ofReal_inj] at value
  rw [value, zero]

#print axioms exists_realTargetTrials

end Hilbert16.CleanRoom
