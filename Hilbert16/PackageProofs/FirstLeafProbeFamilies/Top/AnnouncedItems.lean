import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.SolvedBackgroundDomains
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildItems
import Hilbert16.Retest.FormalArray
set_option autoImplicit false

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Hilbert16.Blueprint Hilbert16.CleanRoom.Series Set Filter

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private def probeChildren (C : PacketCore Tag F n b) (ell : Space m) (p : Fin m) : Finset ℝ :=
  ((earlierChildSet_finite C p ell (ell p)).insert (ell p)).toFinset

private theorem mem_probeChildren (C : PacketCore Tag F n b) (ell : Space m) (p : Fin m)
    (a : ℝ) (ha : a = ell p ∨ a ∈ earlierChildSet C p ell (ell p)) :
    a ∈ probeChildren C ell p := by
  simpa [probeChildren] using ha

/-- Main labels and transition parents for the finite visits of the
prescribed first-leaf chain, announced before its first join. -/
def probeAnnouncedLabels (C : PacketCore Tag F n b) (ell : Space m) :
    Finset (Bool × PacketLabel m) := by
  classical
  exact Finset.univ.biUnion fun p : Fin m =>
    {(true, ⟨p.castSucc, prefixCoefficients ell p⟩), (false, ⟨p.castSucc, prefixCoefficients ell p⟩)} ∪
      (probeChildren C ell p).biUnion (probeChildLabels C ell p)

theorem probeChildLabels_subset_announced (C : PacketCore Tag F n b) (ell : Space m) (p : Fin m)
    (a : ℝ) (ha : a = ell p ∨ a ∈ earlierChildSet C p ell (ell p)) :
    probeChildLabels C ell p a ⊆ probeAnnouncedLabels C ell := by
  classical
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨a, mem_probeChildren C ell p a ha, hx⟩)⟩

theorem probeParent_mem_announced (C : PacketCore Tag F n b) (ell : Space m) (p : Fin m)
    (sign : Bool) :
    (sign, (⟨p.castSucc, prefixCoefficients ell p⟩ : PacketLabel m)) ∈ probeAnnouncedLabels C ell := by
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨p, Finset.mem_univ _, Finset.mem_union_left _ ?_⟩
  cases sign <;> simp

/-- Domains used by the joinless announcement and the actual background
atlas coefficients of the later prescribed visits. -/
def probeAnnouncedDomains (C : PacketCore Tag F n b) (ell : Space m) :
    List (Set (ComplexSpace n)) :=
  (probeAnnouncedLabels C ell).toList.flatMap (fun x =>
    PacketRequest.labelTerminalDomains C x ++ C.labelDomains x) ++
  (List.finRange m).flatMap (fun p => (probeChildren C ell p).toList.flatMap fun a =>
    [true, false].flatMap fun sign => backgroundChildDomains C (probeChildTransition ell sign p a))

theorem probeAnnouncedDomains_label (C : PacketCore Tag F n b) (ell : Space m)
    {x : Bool × PacketLabel m} (listed : x ∈ probeAnnouncedLabels C ell)
    {U : Set (ComplexSpace n)} (domain : U ∈ PacketRequest.labelTerminalDomains C x ++ C.labelDomains x) :
    U ∈ probeAnnouncedDomains C ell :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr listed, domain⟩)

theorem probeAnnouncedDomains_background (C : PacketCore Tag F n b) (ell : Space m)
    (p : Fin m) (a : ℝ) (ha : a = ell p ∨ a ∈ earlierChildSet C p ell (ell p))
    (sign : Bool) {U : Set (ComplexSpace n)}
    (domain : U ∈ backgroundChildDomains C (probeChildTransition ell sign p a)) :
    U ∈ probeAnnouncedDomains C ell := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, List.mem_finRange p,
    List.mem_flatMap.mpr ⟨a, Finset.mem_toList.mpr (mem_probeChildren C ell p a ha),
      List.mem_flatMap.mpr ⟨sign, ?_, domain⟩⟩⟩)
  cases sign <;> simp

theorem probeAnnouncedDomains_nhds (C : PacketCore Tag F n b) (ell : Space m)
    (U : Set (ComplexSpace n)) (domain : U ∈ probeAnnouncedDomains C ell) :
    U ∈ nhds (fun j => (b j : ℂ)) := by
  rcases List.mem_append.mp domain with labels | background
  · obtain ⟨x, _, h⟩ := List.mem_flatMap.mp labels
    rcases List.mem_append.mp h with terminal | item
    · unfold PacketRequest.labelTerminalDomains at terminal
      split_ifs at terminal with last
      · obtain rfl := List.mem_singleton.mp terminal
        exact (C.coefficient x.1 (x.2.terminalExponent last)).domain_open.mem_nhds
          (C.coefficient x.1 (x.2.terminalExponent last)).contains_germ
      · exact (List.not_mem_nil terminal).elim
    · exact C.labelDomains_nhds x U item
  · obtain ⟨p, _, h⟩ := List.mem_flatMap.mp background
    obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨sign, _, h⟩ := List.mem_flatMap.mp h
    exact backgroundDomain_nhds (exists_of_mem_backgroundChildDomains (K := C) h)

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
