import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The numerical flag of an actual matched section

A matched retest on a selected ordinary room supplies an exact
numerical saturation on its anchors after one common thinning.
The old scale values, their triangular backgrounds, and all old
ordinary coordinates are read at that very section. Source:
`02-flags.tex:120–158`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I J : Endpoint source} (p : Retention I J)

/-- The selected common room yields exact retained numerical scales
and ordinary coordinates at all sufficiently late refined anchors. -/
theorem exactReference_of_sameStage {s : ℕ → ℕ} (same : p.SameStage s) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t),
      (∀ a i, J.anchors.flag.scale (t a) (p.node i) = I.anchors.flag.scale (s (t a)) i) ∧
      (∀ a i, J.anchors.point (t a) (Fin.castAdd J.k (p.ordinary i)) = I.anchors.point (s (t a)) (Fin.castAdd I.k i)) := by
  obtain ⟨strict,project,clock,⟨δ,hδ,room⟩,arrays⟩ := same
  have near := Metric.tendsto_nhds.mp J.anchors.ordinary_converges δ hδ
  obtain ⟨N,tail⟩ := eventually_atTop.mp (project.and (room.and near))
  let t (a : ℕ) := a+N
  have ht : StrictMono t := fun _ _ hab => Nat.add_lt_add_right hab _
  refine ⟨t,ht,?_,?_⟩
  · intro a i
    obtain ⟨eq,⟨ε,hε,inside⟩,close⟩ := tail (t a) (Nat.le_add_left _ _)
    have read := (inside (J.anchors.point (t a)) close (by simpa using hε)).2.2.2.1 i
    rw [eq] at read
    change J.field.scale (J.anchors.point (t a)) (p.node i) = I.field.scale (I.anchors.point (s (t a))) i at read
    have scale (X : Endpoint source) (a : ℕ) (i : Fin X.m) :
        X.field.scale (X.anchors.point a) i = X.anchors.flag.scale a i := by
      have inside : X.anchors.point a ∈ X.field.core.realDomain := X.anchors.admissible a
      rw [RealPacketField.scale,dif_pos inside]
      exact (X.anchors.flag_scale a i).symm
    rwa [scale,scale] at read
  · intro a i
    have eq := congrFun (tail (t a) (Nat.le_add_left _ _)).1 (Fin.castAdd I.k i)
    rw [Retention.project,Fin.append_left] at eq
    exact eq

/-- The actual refined packet anchors with their numerical
retentions give the selected numerical saturation. -/
def selectedSaturation (s t : ℕ → ℕ) (hs : StrictMono s) (ht : StrictMono t)
    (scales : ∀ a i, J.anchors.flag.scale (t a) (p.node i) = I.anchors.flag.scale (s (t a)) i)
    (ordinary : ∀ a i, J.anchors.point (t a) (Fin.castAdd J.k (p.ordinary i)) = I.anchors.point (s (t a)) (Fin.castAdd I.k i)) :
    FlagSaturation (packetOrdinaryFlag I.field.core I.anchors) where
  scaleCount := J.m
  freeCount := J.k
  ordinaryCount := J.n
  signature := J.F
  flag := packetOrdinaryFlag J.field.core (reindexPacketRegime J.field.core J.anchors t ht)
  subsequence := s ∘ t
  strictMono := hs.comp ht
  oldNode := p.node
  old_scale := scales
  old_dependent := p.dependent
  old_background a i dep := by
    change J.anchors.flag.background (t a) (p.node i) = I.anchors.flag.background (s (t a)) i
    have left := J.anchors.flag.exact_dependency (t a) (p.node i) (p.dependent i dep)
    have right := I.anchors.flag.exact_dependency (s (t a)) i dep
    have sum : (∑ j, J.F.coefficient (p.node i) j * J.anchors.flag.scale (t a) j) =
        ∑ j, I.F.coefficient i j * I.anchors.flag.scale (s (t a)) j := by
      classical
      let nodes := Finset.univ.map p.node.toEmbedding
      calc
        _ = ∑ j ∈ nodes, J.F.coefficient (p.node i) j * J.anchors.flag.scale (t a) j := by
          symm
          apply Finset.sum_subset (Finset.subset_univ nodes)
          intro j _ outside
          have fresh : j ∉ range p.node := by
            rintro ⟨v,rfl⟩
            exact outside (Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩)
          rw [p.unused i dep j fresh,zero_mul]
        _ = _ := by
          rw [Finset.sum_map]
          apply Finset.sum_congr rfl
          intro j _
          change J.F.coefficient (p.node i) (p.node j) * J.anchors.flag.scale (t a) (p.node j) = _
          rw [p.coefficients i dep j,scales a j]
    rw [scales a i,sum] at left
    linarith
  old_coefficient := p.coefficients
  no_new_old_terms := p.unused
  saturated := J.anchors.flag_saturated.reindex t ht
  retainedOrdinary := p.ordinary
  retained_values := ordinary

#print axioms exactReference_of_sameStage
#print axioms selectedSaturation

end Hilbert16.CleanRoom.Retention
