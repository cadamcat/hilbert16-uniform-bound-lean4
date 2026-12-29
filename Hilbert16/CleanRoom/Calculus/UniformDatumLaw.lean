import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.LocalElimination.TestLaws
/-! # Forgetting the uniform estimates on a tested core -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.LocalElimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A uniform datum law is a complex datum law. -/
theorem UniformDatumLaw.law {C : PacketCore Tag F n b} (h : UniformDatumLaw C) :
    ComplexDatumLaw C := by
  obtain ⟨D, supply, starts, rebases, growth, _⟩ := h
  exact ⟨D, supply, starts, rebases, growth⟩

end Hilbert16.CleanRoom
