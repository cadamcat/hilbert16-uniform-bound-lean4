import Hilbert16.CleanRoom.Leading
/-! # The Hahn series of retained terminal germs -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

private theorem coordinates_add (m : ℕ) (u v : Retest.FlagExponent m) :
    exponentCoordinates m (u + v) = exponentCoordinates m u + exponentCoordinates m v := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    exact congrFun (ih (ofLex u).2 (ofLex v).2) i

/-- Insertion of zero exponents is additive on the retained flag.
Source: `04-calculus.tex:245–285,1107–1137`. -/
def raiseExponentAdd {m M : ℕ} (e : Fin m ↪o Fin M) :
    Retest.FlagExponent m →+ Retest.FlagExponent M where
  toFun := raiseExponent e
  map_zero' := by
    have zero : exponentCoordinates m 0 = 0 := by
      simpa only [exponentOfCoordinates_zero] using exponentCoordinates_ofCoordinates m (0 : Space m)
    rw [raiseExponent, zero, ← exponentOfCoordinates_zero M]
    congr 1
    funext j
    by_cases hj : j ∈ range e
    · obtain ⟨i, rfl⟩ := hj
      rw [extendScaleCoefficient_old] <;> rfl
    · rw [extendScaleCoefficient_new e 0 j hj] <;> rfl
  map_add' u v := by
    apply (exponentCoordinateEquiv M).symm.injective
    change exponentCoordinates M (raiseExponent e (u + v)) =
      exponentCoordinates M (raiseExponent e u + raiseExponent e v)
    simp only [raiseExponent, coordinates_add, exponentCoordinates_ofCoordinates]
    funext j
    by_cases hj : j ∈ range e
    · obtain ⟨i, rfl⟩ := hj
      simp
    · simp [extendScaleCoefficient_new, hj]

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core}
  {source : RootCertificate P B} {E D : Endpoint source}

namespace Retention

variable (p : Retention E D)

end Retention

end Hilbert16.CleanRoom
