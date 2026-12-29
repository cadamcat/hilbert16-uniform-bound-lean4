import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.Separation.ForwardDomains
/-! # Numerical forward thresholds for finite test families -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι}

/-- Every fixed threshold in a controlled family's comparisons is
eventually satisfied on all members of a finite subfamily at once.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem finiteFamily_eventually_ready [Finite ι] (A : ControlledPacketTests F b R ι)
    {H : RateThreshold m}
    (names : ∀ e ∈ H.comparisons, ∃ d ∈ A.threshold.comparisons, e.1 = d.1) :
    ∀ᶠ u in atTop, ∀ i, H.Ready (A.test i).path u := by
  have each (i : ι) : ∀ᶠ u in atTop, H.Ready (A.test i).path u :=
    (eventually_all_finite H.comparisons.finite_toSet).mpr fun e he => by
      obtain ⟨d, hd, same⟩ := names e he
      rw [same]
      exact (A.comparisons_diverge i d hd).eventually_ge_atTop e.2
  exact ((eventually_all_finite (finite_univ : (univ : Set ι).Finite)).mpr
    (fun i _ => each i)).mono fun _ ready i => ready i (mem_univ i)

end Hilbert16.CleanRoom
