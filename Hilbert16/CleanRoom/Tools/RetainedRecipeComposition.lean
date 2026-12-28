import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RelativeRootArrays
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Composition of the retained maps of a chart recipe

A second retest acts on the actual retained arguments of the first.
The resulting formulas are the single retest at the composite
positions. Affine maps keep every ordinary input outside those
positions fixed. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

namespace RetainedAffine

variable {n l N : ℕ} {σ : Fin n ↪ Fin l} {τ : Fin l ↪ Fin N}
  {b c : Space n} {b' c' : Space l} {b'' c'' : Space N}
  {L : Space n ≃L[ℝ] Space n} {L' : Space l ≃L[ℝ] Space l} {L'' : Space N ≃L[ℝ] Space N}

/-- The active affine part and both sets of fixed ordinary
coordinates are preserved under two retained affine maps. -/
theorem compose (old : RetainedAffine σ b c L b' c' L') (new : RetainedAffine τ b' c' L' b'' c'' L'') :
    RetainedAffine (σ.trans τ) b c L b'' c'' L'' := by
  refine ⟨?_,?_,?_⟩
  · intro j
    exact ⟨(new.1 (σ j)).1.trans (old.1 j).1,(new.1 (σ j)).2.trans (old.1 j).2⟩
  · intro x j
    exact (new.2.1 x (σ j)).trans (old.2.1 (x ∘ τ) j)
  · intro j fresh
    by_cases inNew : j ∈ range τ
    · obtain ⟨i,rfl⟩ := inNew
      have outside : i ∉ range σ := fun ⟨a,ha⟩ => fresh ⟨a,congrArg τ ha⟩
      obtain ⟨eq,read⟩ := old.2.2 i outside
      exact ⟨(new.1 i).1.trans (eq.trans (new.1 i).2.symm),
        fun x => (new.2.1 x i).trans (read (x ∘ τ))⟩
    · exact new.2.2 j inNew

#print axioms compose

end RetainedAffine

namespace Retention

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source} (p : Retention E D) (q : Retention D J)

/-- Scalar index casts in two successive retests are the index cast
for the composite retest. -/
theorem compose_slot (i : Fin (E.d+1)) : (p.compose q).slot i = q.slot (p.slot i) := Fin.ext rfl

/-- The exact stored syntax composes, including analytic calls,
derivative directions and exponents at the retained nodes. -/
theorem raise_compose (f : PacketFormula (E.d+1) E.n E.m E.k) :
    (p.compose q).raise f = q.raise (p.raise f) := by
  have exp (γ : Space E.m) : extendScaleCoefficient (p.compose q).node γ =
      extendScaleCoefficient q.node (extendScaleCoefficient p.node γ) := by
    have read := congrArg (exponentCoordinates J.m)
      (p.raiseExponent_comp q (p.compose q) (fun _ => rfl) (exponentOfCoordinates E.m γ))
    simpa only [raiseExponent,exponentCoordinates_ofCoordinates] using read.symm
  unfold raise
  induction f with
  | base i => exact congrArg PacketFormula.base (p.compose_slot q i)
  | ordinary _ | const _ => rfl
  | monomial γ => exact congrArg PacketFormula.monomial (exp γ)
  | add f g hf hg => simp only [PacketFormula.map,hf,hg]
  | mul f g hf hg => simp only [PacketFormula.map,hf,hg]
  | deriv i f hf => simp only [PacketFormula.map,hf]; rfl
  | freeDeriv i f hf => simp only [PacketFormula.map,hf]; rfl
  | analytic a G U fs ih =>
    simp only [PacketFormula.map]
    congr 1
    funext j
    exact ih j

#print axioms compose_slot
#print axioms raise_compose

end Retention

end Hilbert16.CleanRoom
