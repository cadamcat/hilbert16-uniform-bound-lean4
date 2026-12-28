import Hilbert16.Blueprint.FlagCalculus.OneScaleClockTransfer
import Hilbert16.Blueprint.FlagCalculus.OneScaleGeometryCompletion
import Hilbert16.Blueprint.FlagCalculus.OneScaleGeometrySeeds
import Hilbert16.Blueprint.FlagCalculus.OneScalePathIdentity
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.StartRestrictedGeometry
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Compatible future geometry on the same actual one-scale clock -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Retained joins use the SAME original contours at every later finite
order. Before a join is retained, a new compatible contour can be chosen
for the new requested ceiling, on the unchanged entire clock.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77. -/
theorem sourceGeometryExtension {n : ℕ} (start anchor : ℝ) (hanchor : start < anchor)
    (G : AngularGeometry (sourceFreePath start anchor hanchor))
    (R R' : PacketRequest 1 n 1 (0 : Space n)) (later : LaterRequestExtension R R')
    (epsilon : ∀ j, G.epsilon j ≤ R.maximumJoinEpsilon j)
    (background : ∀ sign j l z, z ∈ (G.room sign j).domain →
      (G.determination sign j).background z l = 0) :
    ∃ H : AngularGeometry (sourceFreePath start anchor hanchor),
      R'.jetOrder + R'.taylorOrder ≤ H.jetOrder ∧
      R'.minimumSideWeight ≤ H.sideWeight ∧
      (∀ j, H.epsilon j ≤ R'.maximumJoinEpsilon j) ∧
      (∀ sign j l z, z ∈ (H.room sign j).domain →
        (H.determination sign j).background z l = 0) ∧
      ((∀ sign j z, z ∈ (G.room sign j).domain → |z.im| < 1) →
        ∀ sign j z, z ∈ (H.room sign j).domain → |z.im| < 1) ∧
      ∀ j ∈ R.retainedJoins, H.epsilon j = G.epsilon j ∧
        ∀ sign, (H.room sign j).good = (G.room sign j).good := by
  classical
  by_cases hretained : (0 : Fin 1) ∈ R.retainedJoins
  · obtain ⟨H, horder, hweight, _, hrooms, _, hdet, _, _, hepsilon, _, _, _⟩ :=
      one_scale_geometry_completion_proof (sourceFreePath start anchor hanchor) G
        (one_scale_path_identity_proof _ G) (R'.jetOrder + R'.taylorOrder)
        (max G.sideWeight R'.minimumSideWeight) (le_max_left _ _)
    refine ⟨H, by rw [horder], ?_, ?_, ?_, ?_, ?_⟩
    · rw [hweight]
      exact le_max_right _ _
    · intro j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rw [hepsilon]
      exact (epsilon 0).trans (later.2.1 0 hretained)
    · intro sign j l z hz
      rw [hrooms] at hz
      rw [hdet]
      exact background sign j l z hz
    · intro hG sign j z hz
      rw [hrooms] at hz
      exact hG sign j z hz
    · intro j hj
      refine ⟨congrFun hepsilon j, ?_⟩
      intro sign
      rw [hrooms]
  · obtain ⟨seed, B, horder, hweight, hepsilon, hbackground, hBwidth⟩ :=
      oneScaleSourceGeometry (R'.jetOrder + R'.taylorOrder)
        R'.minimumSideWeight R'.minimumSideWeight_positive
        R'.maximumJoinEpsilon R'.maximumJoinEpsilon_positive 1 zero_lt_one
    obtain ⟨K, hstart, hdet, _, hweight', _, hepsilon', _, _, horder', _, _, _,
      hdomain, _, _⟩ := angular_start_restriction_proof 1 1 singleFreeSignature
        (singleFreePath seed) B (max B.commonStart start) (le_max_left _ _)
    have hKstart : start ≤ K.commonStart := by rw [hstart]; exact le_max_right _ _
    let H := K.sourceClockTransfer start anchor hanchor hKstart
    refine ⟨H, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change R'.jetOrder + R'.taylorOrder ≤ K.jetOrder
      rw [horder']
      exact horder
    · change R'.minimumSideWeight ≤ K.sideWeight
      rw [hweight']
      exact hweight
    · intro j
      change K.epsilon j ≤ R'.maximumJoinEpsilon j
      rw [hepsilon']
      exact hepsilon j
    · intro sign j l z hz
      change (K.determination sign j).background z l = 0
      change z ∈ (K.room sign j).domain at hz
      rw [hdomain sign j] at hz
      rw [hdet]
      exact hbackground sign j l z hz.1
    · intro _ sign j z hz
      change z ∈ (K.room sign j).domain at hz
      rw [hdomain sign j] at hz
      exact hBwidth sign j z hz.1
    · intro j hj
      have hjzero : j = 0 := Subsingleton.elim _ _
      subst j
      exact (hretained hj).elim

#print axioms sourceGeometryExtension

end Hilbert16.Blueprint
