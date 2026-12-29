import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.RootCore
/-! # Old estimates for the central root representative

When the first raw is represented by the common central function, the old
bounds and transitions still hold at the same old marks. At later labels
the literal functions are unchanged.
Source: `04-calculus.tex:90–109,233–241,280–306`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {V : PacketAtlas Tag F n b}

/-- The derivatives and defects of a represented raw pass to the
normalized atlas by equality of the central germ at the root. -/
theorem LiftedBound.onRootAtlas {sign : Bool} {α : PacketLabel m} {L : Tag} {x : ComplexSpace (n + k)}
    {d : ℕ} {M D : ℝ} (h : LiftedBound (V.raw sign α) L x d M D) (positive : 0 < m) :
    LiftedBound ((rootAtlas V positive).raw sign α) L x d M D := by
  change LiftedBound (rootRaw V sign α) L x d M D
  by_cases root : α.1 = 0
  · have eq := label_root root
    rw [eq] at h
    rw [rootRaw_root V sign root]
    obtain ⟨r, bounds⟩ := h
    obtain ⟨s, same⟩ := root_central V r
    refine ⟨s, fun w hw => ⟨?_, fun c => ?_⟩⟩
    · rw [← (jet_congr same w).eq_of_nhds]
      exact (bounds w hw).1
    · rw [← (jet_congr (wirtBar_congr same c) w).eq_of_nhds]
      exact (bounds w hw).2 c
  · rw [rootRaw_of_ne V sign root]
    exact h

private theorem centralRepresentative {sign : Bool} {α : PacketLabel m} {L : Tag} {x : ComplexSpace (n + k)}
    (root : α.1 = 0) (r : RepresentativeAt (V.raw sign α) L x) :
    ∃ r' : RepresentativeAt V.central L x, (V.raw sign α).value r.representative =ᶠ[𝓝 x] V.central.value r'.representative := by
  obtain rfl := label_root root
  exact root_central V r

/-- Replacing the parent of a transition by its central representative
preserves the remainder. The child labels are at positive depth. -/
theorem StepAt.onRootAtlas {sign : Bool} {j : Fin m} {α : Space j.val}
    {log : LiftedFunction Tag (n + k)} {terms : Finset ℝ} {L L' : Tag} {x : ComplexSpace (n + k)} {d : ℕ} {M : ℝ}
    (h : StepAt (V.raw sign ⟨j.castSucc, α⟩) (fun a => V.raw sign (PacketLabel.child j α a))
      log terms L L' x d M) (positive : 0 < m) :
    StepAt ((rootAtlas V positive).raw sign ⟨j.castSucc, α⟩)
      (fun a => (rootAtlas V positive).raw sign (PacketLabel.child j α a)) log terms L L' x d M := by
  change StepAt (rootRaw V sign ⟨j.castSucc, α⟩) (fun a => rootRaw V sign (PacketLabel.child j α a)) log terms L L' x d M
  have child : (fun a => rootRaw V sign (PacketLabel.child j α a)) = fun a => V.raw sign (PacketLabel.child j α a) := by
    funext a
    exact rootRaw_of_ne V sign fun e => Nat.succ_ne_zero _ (congrArg Fin.val e)
  rw [child]
  by_cases root : (⟨j.castSucc, α⟩ : PacketLabel m).1 = 0
  · rw [rootRaw_root V sign root]
    obtain ⟨r, s, f, bounds⟩ := h
    obtain ⟨r', parent⟩ := centralRepresentative root r
    refine ⟨r', s, f, fun w hw => ?_⟩
    have remainder := parent.sub (Filter.EventuallyEq.rfl :
      (fun y => ∑ a : terms, Complex.exp (-(a.val : ℂ) * Complex.exp (log.value f.representative y)) *
          (V.raw sign (PacketLabel.child j α a.val)).value (s a).representative y) =ᶠ[𝓝 x] _)
    exact (le_of_eq (congrArg norm (jet_congr remainder w).eq_of_nhds.symm)).trans (bounds w hw)
  · rw [rootRaw_of_ne V sign root]
    exact h

end Hilbert16.CleanRoom.Series
