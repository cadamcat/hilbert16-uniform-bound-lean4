import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Formulas
import Hilbert16.OrdinaryPacketPackages.Passive.Atoms
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Lift
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.PushFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveJetFacts
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
import Hilbert16.Retest.FormalArray
/-! # Formula evaluations of the passive extension -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

private theorem passiveOldFormula_sum {Tag : Type} {m n q k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b) (r : Space q)
    (fs : List (PacketFormula (passiveCore P q r))) :
    passiveOldFormula (PacketFormula.sum fs) =
      PacketFormula.sum (fs.map passiveOldFormula) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change PacketFormula.add (passiveOldFormula f)
      (passiveOldFormula (PacketFormula.sum fs)) = _
    rw [ih]
    rfl

private theorem passiveOldFormula_atoms {Tag : Type} {m n q k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b) (r : Space q)
    (f : PacketFormula (passiveCore P q r)) (hf : PureFormula f) :
    (passiveOldFormula f).atoms = f.atoms.map passiveOldAtom := by
  induction f with
  | constant => rfl
  | coordinate => rfl
  | atom a => rfl
  | add f g ihf ihg =>
      simp [passiveOldFormula, PacketFormula.atoms, ihf hf.1, ihg hf.2]
  | mul f g ihf ihg =>
      simp [passiveOldFormula, PacketFormula.atoms, ihf hf.1, ihg hf.2]
  | inv f ih => simpa [passiveOldFormula, PacketFormula.atoms] using ih hf
  | exp f ih => simpa [passiveOldFormula, PacketFormula.atoms] using ih hf
  | differentiate slot f ih => exact False.elim hf

private theorem passiveOldFormula_pure {Tag : Type} {m n q k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b) (r : Space q)
    (f : PacketFormula (passiveCore P q r)) (hf : PureFormula f) :
    PureFormula (passiveOldFormula f) := by
  induction f with
  | constant => trivial
  | coordinate => trivial
  | atom => trivial
  | add f g hf' hg' => exact ⟨hf' hf.1, hg' hf.2⟩
  | mul f g hf' hg' => exact ⟨hf' hf.1, hg' hf.2⟩
  | inv f hf' => exact hf' hf
  | exp f hf' => exact hf' hf
  | differentiate slot f hf' => trivial

private theorem passiveOldFormula_eval {Tag : Type} {m n q k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b) (r : Space q)
    (v : PacketAtom P.core → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula (passiveCore P q r)) (hf : PureFormula f) :
    f.eval (fun a x => v (passiveOldAtom a)
      (passiveInputProjection (𝕜 := ℂ) n q k x)) =
      fun x => (passiveOldFormula f).eval v
        (passiveInputProjection (𝕜 := ℂ) n q k x) := by
  induction f with
  | constant => rfl
  | coordinate => exact False.elim hf
  | atom a => rfl
  | add f g hf' hg' =>
      funext x
      simp only [PacketFormula.eval, passiveOldFormula, hf' hf.1, hg' hf.2]
  | mul f g hf' hg' =>
      funext x
      simp only [PacketFormula.eval, passiveOldFormula, hf' hf.1, hg' hf.2]
  | inv f hf' =>
      funext x
      simp only [PacketFormula.eval, passiveOldFormula, hf' hf]
  | exp f hf' =>
      funext x
      simp only [PacketFormula.eval, passiveOldFormula, hf' hf]
  | differentiate slot f hf' => exact False.elim hf

private theorem passiveOldFormula_regular {Tag : Type} {m n q k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b) (r : Space q)
    (v : PacketAtom P.core → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula (passiveCore P q r)) (hf : PureFormula f)
    (x : ComplexSpace ((n + q) + k)) :
    f.RegularAt (fun a x => v (passiveOldAtom a)
      (passiveInputProjection (𝕜 := ℂ) n q k x)) x ↔
      (passiveOldFormula f).RegularAt v (passiveInputProjection (𝕜 := ℂ) n q k x) := by
  induction f generalizing x with
  | constant => rfl
  | coordinate => exact False.elim hf
  | atom a => rfl
  | add f g hf' hg' =>
      simp only [PacketFormula.RegularAt, passiveOldFormula, hf' hf.1, hg' hf.2]
  | mul f g hf' hg' =>
      simp only [PacketFormula.RegularAt, passiveOldFormula, hf' hf.1, hg' hf.2]
  | inv f hf' =>
      simp only [PacketFormula.RegularAt, passiveOldFormula, hf' hf,
        passiveOldFormula_eval P r v f hf]
  | exp f hf' => simp only [PacketFormula.RegularAt, passiveOldFormula, hf' hf]
  | differentiate slot f hf' => exact False.elim hf

/-- The old formulas of the transition, normalization and background-transition
formulas are the same formulas of the old core (induction on the summed list,
as `oldFormula_transition`); an old evaluation of the old formula of a pure
formula lifts along an extended test: atom domains are the old ones; at each
point take the preimage of the old local set under the input projection and
the old atom values composed with the projection (representatives of a pulled
function are the old ones), the formula commutes with the composition (pure
formulas), and the jets of the composed formula are `passiveLiftedJet` of the
old jets by `passiveJetFacts` (smoothness: `formula_contDiffOn`).
Source: 04-calculus.tex:101–109,1089–1144. -/
theorem passiveFormulaFacts {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q) : PassiveFormulaFacts P q r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sign j α terms
    simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg]
    change PacketFormula.add _ (PacketFormula.mul _
      (passiveOldFormula (PacketFormula.sum _))) = _
    rw [passiveOldFormula_sum, List.map_map]
    rfl
  · intro sign j ν
    simp only [PacketFormula.normalization]
    change PacketFormula.exp (passiveOldFormula (PacketFormula.sum _)) = _
    rw [passiveOldFormula_sum, List.map_ofFn]
    rfl
  · intro l sign j terms
    simp only [PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg]
    change PacketFormula.add _ (PacketFormula.mul _
      (passiveOldFormula (PacketFormula.sum _))) = _
    rw [passiveOldFormula_sum, List.map_map]
    rfl
  · intro l sign j α terms
    simp only [PacketFormula.backgroundLabelTransition, PacketFormula.sub,
      PacketFormula.neg]
    change PacketFormula.add _ (PacketFormula.mul _
      (passiveOldFormula (PacketFormula.sum _))) = _
    rw [passiveOldFormula_sum, List.map_map]
    rfl
  · intro W U R L E f hf D V a ha
    have ha' : passiveOldAtom a ∈ (passiveOldFormula f).atoms := by
      rw [passiveOldFormula_atoms P r f hf]
      exact List.mem_map_of_mem ha
    have hdomain : a.domain (L.evaluation E) = (passiveOldAtom a).domain E := by
      cases a <;> rfl
    rw [hdomain]
    exact V.atom_domains (passiveOldAtom a) ha'
  · intro W U R L E f hf D V z hz
    obtain ⟨O₀, v₀, hO₀, hzO₀, hrep, hreg, hjet⟩ := V.local_formula z hz
    let π : ComplexSpace ((n + q) + k) →L[ℂ] ComplexSpace (n + k) :=
      passiveInputProjection (𝕜 := ℂ) n q k
    let O : Set (ComplexSpace ((n + q) + k)) := π ⁻¹' O₀
    let v : PacketAtom (passiveCore P q r) → ComplexSpace ((n + q) + k) → ℂ :=
      fun a x => v₀ (passiveOldAtom a) (π x)
    have hinput (w : ℂ) : π (L.test.input w) = U.input w := by
      simpa only [π, PassiveLift.test] using
        (passiveExtendTest_input U R L.ordinary L.anchor L.anchor_eq L.range L.start_le
          L.value_eq w)
    have hO : IsOpen O := by
      exact hO₀.preimage π.continuous
    have hzO : L.test.input z ∈ O := by
      change π (L.test.input z) ∈ O₀
      rw [hinput]
      exact hzO₀
    refine ⟨O, v, hO, hzO, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨ρ, htag, hdom, heq⟩ := hrep (passiveOldAtom a) (by
        rw [passiveOldFormula_atoms P r f hf]
        exact List.mem_map_of_mem ha)
      cases a <;>
        (refine ⟨ρ, ?_, ?_, ?_⟩
         · exact htag
         · intro x hx
           have hx₀ : π x ∈ O₀ := hx
           simpa [PacketAtom.function, passiveOldAtom, passiveCore, passiveAtlas,
             passivePull, LiftedFunction.linearPullback] using hdom hx₀
         · intro x hx
           have hx₀ : π x ∈ O₀ := hx
           simpa [v, PacketAtom.function, passiveOldAtom, passiveCore, passiveAtlas,
             passivePull, LiftedFunction.linearPullback] using heq hx₀)
    · intro x hx
      have hx₀ : π x ∈ O₀ := hx
      exact (passiveOldFormula_regular P r v₀ f hf x).mpr (hreg (π x) hx₀)
    · have hpure : PureFormula (passiveOldFormula f) := passiveOldFormula_pure P r f hf
      have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) ((passiveOldFormula f).eval v₀) O₀ := by
        refine formula_contDiffOn v₀ hO₀ _ hpure (fun a ha => ?_) hreg
        obtain ⟨ρ, -, hdom, heq⟩ := hrep a ha
        exact ((a.function.smooth ρ).mono hdom).congr heq
      let g : ComplexSpace (n + k) → ℂ := (passiveOldFormula f).eval v₀
      have heval : f.eval v = g ∘ π := by
        funext x
        exact congrFun (passiveOldFormula_eval P r v₀ f hf) x
      have hjets := (passiveJetFacts n q k).2.2 g O₀ hO₀ hsmooth
        (L.test.input z) (by rw [hinput]; exact hzO₀)
      intro word
      cases hword : passiveUnliftWord n q k word with
      | none =>
          rw [heval]
          simp only [passiveLiftedJet, hword]
          exact (hjets.2 word hword).symm
      | some oldWord =>
          have hlift : passiveLiftWord n q k oldWord = word :=
            (passiveJetFacts n q k).2.1 word oldWord hword
          have hleft : passiveLiftedJet n q k V.jet
              (passiveLiftWord n q k oldWord) z = V.jet oldWord z := by
            unfold passiveLiftedJet
            rw [(passiveJetFacts n q k).1 oldWord]
          have hright : complexIndependentJet (passiveLiftWord n q k oldWord)
              (g ∘ π) (L.test.input z) =
                complexIndependentJet oldWord g (U.input z) := by
            rw [hjets.1 oldWord, hinput]
          rw [heval, ← hlift, hleft, hjet oldWord]
          exact hright.symm

end Hilbert16.OrdinaryPacketPackages
