import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedSupport
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.UnusedFree
import Hilbert16.CleanRoom.UnusedHistory
import Hilbert16.CleanRoom.UnusedMonomials
import Hilbert16.CleanRoom.UnusedNames
import Hilbert16.CleanRoom.UnusedScales
/-! # Exact readings on the retained free coordinates

The old ordinary neighborhood has a fixed radius. At each late
anchor the free neighborhood need only restrict the retained
inputs. To see this, restore every other free value to its anchor,
apply the initial comparison, and then use independence on the
two actual points of the refined room.
Source: `04-calculus.tex:95–127,1107–1137`, `05-elimination.tex:233–245,383–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I : Endpoint source}
  {p : Retention X I} {s : ℕ → ℕ}

def reads (p : Retention X I) (x : Space (I.n + I.k)) : Prop :=
  p.project x ∈ X.field.core.realDomain ∧
  (∀ i, I.field.scale x (p.node i) = X.field.scale (p.project x) i) ∧
  ∀ i, (I.slots (p.slot i)).value x = (X.slots i).value (p.project x)

theorem reads.of_retained {x y : Space (I.n + I.k)} (h : p.reads y)
    (start : p.Starts s) (hx : x ∈ I.field.core.realDomain) (hy : y ∈ I.field.core.realDomain)
    (pair : FreePair (range p.free) x y) : p.reads x := by
  have eq : p.project x = p.project y := by
    funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · simp only [project, Fin.append_left, pair.ordinary]
    · simp only [project, Fin.append_right]
      exact pair.free _ ⟨i, rfl⟩
  unfold reads
  rw [eq]
  refine ⟨h.1, fun i => ?_, fun i => ?_⟩
  · exact (start.unused.retained_scale p.closed_rows (p.node i) ⟨i, rfl⟩ _ hx _ hy pair).trans
      (h.2.1 i)
  · exact (start.unused.1 _ ⟨i,rfl⟩ _ hx _ hy pair).trans (h.2.2 i)

theorem Starts.readings (start : p.Starts s) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ I.field.core.realDomain, dist (I.field.ordinaryInput x) I.b < r →
      (∀ j, dist (I.field.freeInput x (p.free j))
        (I.field.freeInput (I.anchors.point a) (p.free j)) < ε) → p.reads x := by
  classical
  rcases start with ⟨rfl, ep, _⟩ | rest
  · obtain rfl := eq_of_heq ep
    refine ⟨1, one_pos, Eventually.of_forall fun _ => ⟨1, one_pos, ?_⟩⟩
    intro x hx _ _
    rw [reads, identity_project]
    exact ⟨hx, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨r, hr, tail⟩ := rest.1.1.2.2.2.1
  refine ⟨r, hr, ?_⟩
  filter_upwards [tail] with a ha
  obtain ⟨ε, hε, applyAt⟩ := ha
  refine ⟨ε, hε, ?_⟩
  intro x hx ord fixed
  let v : Space I.k := fun i =>
    if i ∈ range p.free then I.field.freeInput x i else I.field.freeInput (I.anchors.point a) i
  let y := Fin.append (I.field.ordinaryInput x) v
  have same : I.field.ordinaryInput y = I.field.ordinaryInput x :=
    funext fun i => Fin.append_left _ _ i
  have free : I.field.freeInput y = v := funext fun i => Fin.append_right _ _ i
  have near : dist (I.field.freeInput y) (I.field.freeInput (I.anchors.point a)) < ε := by
    rw [free, dist_pi_lt_iff hε]
    intro i
    by_cases keep : i ∈ range p.free
    · obtain ⟨j, rfl⟩ := keep
      simpa only [v, ite_eq_left (show p.free j ∈ range p.free from ⟨j, rfl⟩)] using fixed j
    simpa only [v, ite_eq_right keep, dist_self] using hε
  obtain ⟨hy, domain, _, scale, slots⟩ := applyAt y (by rwa [same]) near
  have pair : FreePair (range p.free) x y := by
    refine ⟨fun i => (congrFun same i).symm, fun i hi => ?_⟩
    exact ((congrFun free i).trans (ite_eq_left hi)).symm
  exact reads.of_retained (y := y) ⟨domain, scale, slots⟩ (Or.inr rest) hx hy pair

#print axioms reads.of_retained
#print axioms Starts.readings

end Hilbert16.CleanRoom.Retention
