import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.SourceGeometry
/-!
# Collar Defects

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

end

section

end

section

end

section

/-- A logarithmic norm bound controls the actual norm. -/
theorem norm_le_exp_of_logPlusNorm_le {x : ℂ} {L : ℝ} (h : logPlusNorm x ≤ L) : ‖x‖ ≤ Real.exp L := by
  have hpos : 0 < max (1 : ℝ) ‖x‖ := zero_lt_one.trans_le (le_max_left _ _)
  calc
    ‖x‖ ≤ max 1 ‖x‖ := le_max_right _ _
    _ = Real.exp (Real.log (max 1 ‖x‖)) := (Real.exp_log hpos).symm
    _ ≤ _ := Real.exp_le_exp.mpr h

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

/-- Combine two permitted finite numerical thresholds. -/
noncomputable def combineCoupledFarThreshold (left right : CoupledFarThreshold G) : CoupledFarThreshold G where
  threshold := ⟨left.threshold.comparisons ++ right.threshold.comparisons⟩
  expressions := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact left.expressions e he
    · exact right.expressions e he
  packet_ready := fun i u h => left.packet_ready i u (fun e he => h e (List.mem_append_left _ he))

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- combineCoupledFarThreshold ready. -/
theorem combineCoupledFarThreshold_ready {left right : CoupledFarThreshold G} {i : ι} {u : ℝ}
    (h : (combineCoupledFarThreshold left right).threshold.Ready (A.test i).path u) :
    left.threshold.Ready (A.test i).path u ∧ right.threshold.Ready (A.test i).path u :=
  ⟨fun e he => h e (List.mem_append_left _ he), fun e he => h e (List.mem_append_right _ he)⟩

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
