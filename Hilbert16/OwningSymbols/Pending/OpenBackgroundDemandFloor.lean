import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.Pending.BackgroundDemandMono
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
/-! # Open domains for the background tail floor -/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-! ### The fixed list of an item-free background demand

The list is the one used for `backgroundDemand_floor`: coefficient domains of the two
root labels, base domains of the domain uses read off those labels, and the ball of
their label radius around the germ point. The same list is open when the core's
label and use domains are open, since a metric ball is open. -/

private lemma bgFloor_foldr_min_pos {α : Type} (f : α → ℝ) (hf : ∀ x, 0 < f x) (l : List α) :
    0 < (l.map f).foldr min 1 := by
  induction l with
  | nil => exact one_pos
  | cons a t ih => exact lt_min (hf a) ih

/-- The radius of the background demand at the roots `⟨p, π⟩`: the least label radius of its two
root labels, at most `1`. -/
private def bgFloor_radius (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val) : ℝ :=
  ((PacketRequest.rootPair p π).toList.map (labelRadius (C.backgroundAtlas l))).foldr min 1

private lemma bgFloor_radius_pos (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val) :
    0 < bgFloor_radius C l p π := by
  unfold bgFloor_radius
  exact bgFloor_foldr_min_pos _ (fun x => labelRadius_pos _ x) _

/-- A root label has first coordinate `p.castSucc`. -/
private lemma bgFloor_rootPair_fst {p : Fin m} {π : Space p.val} {x : Bool × PacketLabel m}
    (hx : x ∈ PacketRequest.rootPair p π) : x.2.1 = p.castSucc := by
  unfold PacketRequest.rootPair at hx
  rcases Finset.mem_insert.mp hx with h | h
  · subst h
    rfl
  · rw [Finset.mem_singleton] at h
    subst h
    rfl

private lemma bgFloor_castSucc_ne_last (p : Fin m) : p.castSucc ≠ Fin.last m := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_last] at hv
  have := p.isLt
  omega

/-- The domain use that `labelBackgroundUse` reads off a label is built from that label. -/
private lemma bgFloor_labelUse_eq {l : Fin m} {x : Bool × PacketLabel m}
    {u : PacketDomainUse m} (h : labelBackgroundUse l x = some u) :
    u.sign = x.1 ∧ u.label = x.2 := by
  unfold labelBackgroundUse at h
  split at h
  · cases Option.some.inj h
    exact ⟨rfl, rfl⟩
  · cases h

/-- The domain uses that the background demand reads off the two root labels. -/
private def bgFloor_rootUses (l p : Fin m) (π : Space p.val) : List (PacketDomainUse m) :=
  (PacketRequest.rootPair p π).toList.filterMap (labelBackgroundUse l)

private lemma bgFloor_rootUses_fst {l p : Fin m} {π : Space p.val} {u : PacketDomainUse m}
    (hu : u ∈ bgFloor_rootUses l p π) : u.label.1 = p.castSucc := by
  unfold bgFloor_rootUses at hu
  obtain ⟨x, hx, hfx⟩ := List.mem_filterMap.mp hu
  rw [(bgFloor_labelUse_eq hfx).2]
  exact bgFloor_rootPair_fst (Finset.mem_toList.mp hx)

/-- The one list of ordinary domains of every item-free background demand: the coefficient
domains of the two root labels, the base domains of the two domain uses read off them, and the
ball of radius `bgFloor_radius` around the germ point. -/
private def bgFloor_list (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val) :
    List (Set (ComplexSpace n)) :=
  (PacketRequest.rootPair p π).toList.flatMap C.labelDomains ++
    (bgFloor_rootUses l p π).flatMap C.useDomains ++
    [Metric.ball (germPoint b) (bgFloor_radius C l p π)]

private lemma bgFloor_list_nhds (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val) :
    ∀ U ∈ bgFloor_list C l p π, U ∈ nhds (fun j => (b j : ℂ)) := by
  intro U hU
  unfold bgFloor_list at hU
  rcases List.mem_append.mp hU with h | h
  · rcases List.mem_append.mp h with h1 | h1
    · obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp h1
      exact C.labelDomains_nhds x U hx
    · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp h1
      exact C.useDomains_nhds u U hu
  · rw [List.mem_singleton] at h
    subst h
    exact Metric.ball_mem_nhds _ (bgFloor_radius_pos C l p π)

private lemma bgFloor_list_open (C : PacketCore Tag F n b)
    (hlabel : ∀ x U, U ∈ C.labelDomains x → IsOpen U)
    (huse : ∀ u U, U ∈ C.useDomains u → IsOpen U)
    (l p : Fin m) (π : Space p.val) :
    ∀ U ∈ bgFloor_list C l p π, IsOpen U := by
  intro U hU
  unfold bgFloor_list at hU
  rcases List.mem_append.mp hU with h | h
  · rcases List.mem_append.mp h with h1 | h1
    · obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp h1
      exact hlabel x U hx
    · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp h1
      exact huse u U hu
  · rw [List.mem_singleton] at h
    subst h
    exact Metric.isOpen_ball

private lemma bgFloor_ball_mem (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val) :
    Metric.ball (germPoint b) (bgFloor_radius C l p π) ∈ bgFloor_list C l p π := by
  unfold bgFloor_list
  exact List.mem_append.mpr (Or.inr (List.mem_singleton_self _))

private lemma bgFloor_labels_root (l p : Fin m) (π : Space p.val) (E : PacketRequest m n k b)
    (hlab : E.labels ⊆ PacketRequest.rootPair p π) (hdu : E.domainUses = []) :
    (backgroundDemand l p π E).labels = PacketRequest.rootPair p π := by
  exact Finset.union_eq_right.mpr hlab

private lemma bgFloor_requestRadius (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val)
    (E : PacketRequest m n k b) (hlab : E.labels ⊆ PacketRequest.rootPair p π) (hdu : E.domainUses = []) :
    requestRadius (C.backgroundAtlas l) (backgroundDemand l p π E) = bgFloor_radius C l p π := by
  unfold requestRadius bgFloor_radius
  rw [bgFloor_labels_root l p π E hlab hdu]

private lemma bgFloor_larger (V : PacketAtlas Tag F n b) (R : PacketRequest m n k b) :
    (leafRoomRequest V R).ordinary.larger =
      R.ordinary.larger ∩ Metric.ball (germPoint b) (2 * requestRadius V R) := rfl

private lemma bgFloor_smaller (V : PacketAtlas Tag F n b) (R : PacketRequest m n k b) :
    (leafRoomRequest V R).ordinary.smaller =
      R.ordinary.smaller ∩ Metric.ball (germPoint b) (requestRadius V R) := rfl

/-- A domain use of the leaf-room background demand of an item-free request is one of the two
uses read off the roots. -/
private lemma bgFloor_mem_rootUses {l p : Fin m} {π : Space p.val} {E : PacketRequest m n k b}
    {V : PacketAtlas Tag F n b} (hlab : E.labels ⊆ PacketRequest.rootPair p π)
    (hdu : E.domainUses = []) (htr : E.transitions = []) {u : PacketDomainUse m}
    (hu : u ∈ (leafRoomRequest V (backgroundDemand l p π E)).domainUses) :
    u ∈ bgFloor_rootUses l p π := by
  have hu' : u ∈ (backgroundDemand l p π E).domainUses := hu
  simp only [mem_backgroundDemand_uses, backgroundGeneratedUses, hdu, htr,
    List.filter_nil, List.map_nil, List.not_mem_nil, false_or, List.append_nil] at hu'
  obtain ⟨x, hx, hfx⟩ := List.mem_filterMap.mp hu'
  unfold bgFloor_rootUses
  refine List.mem_filterMap.mpr ⟨x, ?_, hfx⟩
  rw [Finset.mem_toList] at hx ⊢
  rcases Finset.mem_union.mp hx with h | h
  · exact hlab h
  · exact h

/- Proof sketch. Reuse the concrete `bgFloor_list` and the DemandFloor proof
of `backgroundDemand_floor`. Its root label lists are open by `hlabel`, its
root use lists by `huse`, and its radius ball by `isOpen_ball`. Expose private
helpers through OpenPrivate if needed; keep the same radius and fixed list.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–54. -/
/-- The background tail has a fixed floor of open neighbourhoods when the core's
label and use domains are open. Source: 03-separation.tex:91–98; 04-calculus.tex:46–54. -/
theorem backgroundDemand_open_floor (C : PacketCore Tag F n b)
    (hlabel : ∀ x U, U ∈ C.labelDomains x → IsOpen U)
    (huse : ∀ u U, U ∈ C.useDomains u → IsOpen U)
    (l p : Fin m) (π : Space p.val) :
    ∃ Lst : List (Set (ComplexSpace n)),
      (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
      (∀ U ∈ Lst, IsOpen U) ∧
      ∀ E : PacketRequest m n k b, E.ItemFree (PacketRequest.rootPair p π) →
        DemandFloor C Lst E (backgroundRoomDemand (C.backgroundAtlas l) l p π E) := by
  refine ⟨bgFloor_list C l p π, bgFloor_list_nhds C l p π,
    bgFloor_list_open C hlabel huse l p π, fun E hE => ?_⟩
  obtain ⟨hlab, hdu, htr, hreq⟩ := hE
  have cut : backgroundCutLabels p π E = (backgroundDemand l p π E).labels := by
    simp [backgroundCutLabels, backgroundDemand, backgroundTerminalKeys, hdu]
  have room : backgroundRoomDemand (C.backgroundAtlas l) l p π E =
      leafRoomRequest (C.backgroundAtlas l) (backgroundDemand l p π E) := by
    unfold backgroundRoomDemand
    rw [cut]
    rfl
  rw [room]
  have hPlab : (leafRoomRequest (C.backgroundAtlas l) (backgroundDemand l p π E)).labels =
      PacketRequest.rootPair p π := bgFloor_labels_root l p π E hlab hdu
  have hPtr : (leafRoomRequest (C.backgroundAtlas l) (backgroundDemand l p π E)).transitions = [] :=
    htr
  have hPreq : (leafRoomRequest (C.backgroundAtlas l)
      (backgroundDemand l p π E)).ordinaryDomainRequirements = [] := hreq
  have hPrad : requestRadius (C.backgroundAtlas l) (backgroundDemand l p π E) =
      bgFloor_radius C l p π := bgFloor_requestRadius C l p π E hlab hdu
  have hpos := bgFloor_radius_pos C l p π
  have h2 : bgFloor_radius C l p π ≤ 2 * bgFloor_radius C l p π := by linarith
  unfold DemandFloor
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign α hα hnew
    exfalso
    unfold PacketRequest.NewLabel at hnew
    rcases hnew with ⟨hmem, _⟩ | ⟨u, hu, _, _, hul⟩ | ⟨t, ht, _⟩
    · rw [hPlab] at hmem
      have h1 : α.1 = p.castSucc := bgFloor_rootPair_fst hmem
      exact bgFloor_castSucc_ne_last p (h1.symm.trans hα)
    · have h1 := bgFloor_rootUses_fst (bgFloor_mem_rootUses hlab hdu htr hu)
      rw [hul] at h1
      exact bgFloor_castSucc_ne_last p (h1.symm.trans hα)
    · rw [hPtr] at ht
      simp at ht
  · intro U hU _
    rw [hPreq] at hU
    simp at hU
  · intro U hU
    unfold PacketRequest.NewItemDomain at hU
    unfold bgFloor_list
    rcases hU with ⟨t, ht, _, _⟩ | ⟨x, hx, _, hUx⟩ | ⟨u, hu, _, hUu⟩
    · rw [hPtr] at ht
      simp at ht
    · rw [hPlab] at hx
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
        (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr hx, hUx⟩))))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
        (List.mem_flatMap.mpr ⟨u, bgFloor_mem_rootUses hlab hdu htr hu, hUu⟩))))
  · intro V W hV hW hWV hcl
    have hball : closure V ⊆ Metric.ball (germPoint b) (bgFloor_radius C l p π) :=
      hcl _ (bgFloor_ball_mem C l p π)
    have hVc : V ⊆ closure V := subset_closure
    rw [bgFloor_larger, bgFloor_smaller, hPrad]
    exact ⟨Set.subset_inter hV ((hVc.trans hball).trans (Metric.ball_subset_ball h2)),
      Set.subset_inter hW ((hWV.trans hVc).trans hball)⟩

end Hilbert16.OwningSymbols
