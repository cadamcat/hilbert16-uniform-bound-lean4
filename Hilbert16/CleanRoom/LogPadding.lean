import Hilbert16.Blueprint.Controls
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.LogRemainder
/-! # The affine log remainder in the retained coordinates

An extra ordinary variable receives coefficient zero. Thus
the exponential on the enlarged tuple is the original
exponential after projection, even for complex arguments.
Source: `05-elimination.tex:103–115,138–155,254–269,310–332`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d l : ℕ}

namespace PacketFormula

def logOperation (c : ℝ) (a : Space n) (z : ComplexSpace n) : ℂ :=
  Complex.exp (-((c : ℂ) + ∑ j, (a j : ℂ) * z j))

def pad (σ : Fin n ↪ Fin l) (a : Space n) : Space l := by
  classical
  exact fun j => if used : j ∈ range σ then a used.choose else 0

theorem pad_apply (σ : Fin n ↪ Fin l) (a : Space n) (i : Fin n) :
    pad σ a (σ i) = a i := by
  have used : σ i ∈ range σ := ⟨i, rfl⟩
  rw [pad, dite_eq_left used, σ.injective used.choose_spec]

theorem pad_zero (σ : Fin n ↪ Fin l) (a : Space n)
    (j : Fin l) (unused : j ∉ range σ) :
    pad σ a j = 0 := by rw [pad, dite_eq_right unused]

/-- The coefficients on the arguments determine the affine form. -/
theorem pad_logInputs (a : Space n) : pad (logInputs a).toEmbedding (a ∘ logInputs a) = a := by
  funext j
  by_cases used : j ∈ range (logInputs a)
  · obtain ⟨i, rfl⟩ := used
    exact pad_apply (logInputs a).toEmbedding (a ∘ logInputs a) i
  · rw [pad_zero _ _ j used]
    exact (not_not.mp fun ne => used ((logInputs_range a j).mpr ne)).symm

end PacketFormula

variable {T : Type} {e : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U E : Endpoint source}
  {p : CommonInputs U E e}

end Hilbert16.CleanRoom
