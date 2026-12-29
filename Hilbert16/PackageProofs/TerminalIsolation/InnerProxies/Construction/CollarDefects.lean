import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.SourceGeometry
/-!
# Collar Defects

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction

section

end

section

end

section

end

section

end

section

/-- The actual collar lies inward of both original sides and in the next
original band. -/
theorem collar_inward_next {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {j : Fin m} (hj : j.val + 1 < m)
    {z : ℂ} (hz : z ∈ (geometry.room sign j).collar) :
    z ∈ (geometry.room sign ⟨j.val + 1, hj⟩).domain ∧
      signedHeight sign z < (geometry.room sign j).side z.re ∧
      signedHeight sign z < (geometry.room sign ⟨j.val + 1, hj⟩).side z.re := by
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hz.2
  have hside := (geometry.room sign j).side_positive z.re hz.1.1
  have horder := ((geometry.room sign j).ordered z.re hz.1.1).2.1
  have hown : signedHeight sign z < (geometry.room sign j).side z.re := by linarith
  have hfringe : z ∈ (geometry.room sign j).fringe := ⟨hz.1, by linarith, hown.le⟩
  have hstart : geometry.commonStart < z.re := by
    simpa only [geometry.common_start] using hz.1.1
  exact ⟨geometry.fringe_overlap sign j hj hfringe, hown,
    hown.trans (side_height_strictMono geometry sign hstart (by change j.val < j.val + 1; omega))⟩

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

end

end Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction
