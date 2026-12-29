import Hilbert16.CleanRoom.Calculus.PreparedRouteRetest
/-! # The common root comparison of terminal coefficient arrays

Zero insertion of scale exponents and ordinary coordinate pullback
compose exactly. Thus two terminal array tests against the same
root presentation also compare their terminal arrays on the
relative flag, when the retained embeddings commute.
Source: `04-calculus.tex:245–285,1107–1137`. -/

noncomputable section

namespace Hilbert16.CleanRoom.PreparedRetention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {later : LaterWordsFamily} {O E D : PreparedEndpoint later source}
  (r : PreparedRetention O E) (p : PreparedRetention E D) (s : PreparedRetention O D)

/-- Zero insertion of exponent coordinates composes through successive
retained node embeddings. Source: `04-calculus.tex:1107–1137`. -/
theorem raiseExponent_of_composed_nodes {a b c : ℕ}
    (e : Fin a ↪o Fin b) (f : Fin b ↪o Fin c) (g : Fin a ↪o Fin c)
    (node : ∀ i, f (e i) = g i) (ν : Retest.FlagExponent a) :
    raiseExponent f (raiseExponent e ν) = raiseExponent g ν := by
  apply (exponentCoordinateEquiv c).symm.injective
  change exponentCoordinates c (raiseExponent f (raiseExponent e ν)) =
    exponentCoordinates c (raiseExponent g ν)
  simp only [raiseExponent,exponentCoordinates_ofCoordinates]
  funext j
  by_cases h : j ∈ range f
  · obtain ⟨i,rfl⟩ := h
    rw [extendScaleCoefficient_old]
    by_cases h' : i ∈ range e
    · obtain ⟨l,rfl⟩ := h'
      rw [extendScaleCoefficient_old,node,extendScaleCoefficient_old]
    · have outside : f i ∉ range g := by
        rintro ⟨l,hl⟩
        exact h' ⟨l,f.injective ((node l).trans hl)⟩
      rw [extendScaleCoefficient_new _ _ _ h',extendScaleCoefficient_new _ _ _ outside]
  · have outside : j ∉ range g := by
      rintro ⟨l,hl⟩
      exact h ⟨e l,(node l).trans hl⟩
    rw [extendScaleCoefficient_new _ _ _ h,extendScaleCoefficient_new _ _ _ outside]

end Hilbert16.CleanRoom.PreparedRetention
