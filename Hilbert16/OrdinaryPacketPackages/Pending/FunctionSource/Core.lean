import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Items
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateItemListsNhds
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateItemListsOpen
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateTransitionListsBudget
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Atlas
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
/-! # The function core on the retained packet flag -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The product room cuts only the ordinary inputs to the real points of the
holomorphic domain. -/
def Input.productRoom (A : Input n b) (C : PacketCore Tag F n b) : ProductRoom C where
  ordinary := C.ordinaryDomain ∩ {t | (fun j => (t j : ℂ)) ∈ A.domain}
  ordinary_open := C.ordinaryDomain_open.inter (A.isOpen.preimage
    (continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)))
  ordinary_contains := ⟨C.ordinary_contains, A.contains⟩
  ordinary_subset := inter_subset_left
  free := C.freeDomain
  free_open := C.freeDomain_open
  free_subset := subset_rfl

private def realOrdinaryProjection (n k : ℕ) : Space (n + k) →L[ℝ] ComplexSpace n :=
  ContinuousLinearMap.pi fun j =>
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (Fin.castAdd k j))

/-- The function core keeps the flag, background atlases, logarithms and cutoff
functions. Each item lists the original coordinate source domains and the
holomorphic argument domain.
Source: 04-calculus.tex:95–158,210–285,623–652. -/
def Input.core (A : Input n b) (P : RealPacketField Tag F n b) : PacketCore Tag F n b :=
  { (A.productRoom P.core).core with
    toPacketAtlas := A.atlas P
    realCentral := fun x hx =>
      ⟨(P.core.realCentral x ((A.productRoom P.core).real_subset hx)).representative,
        ⟨(P.core.realCentral x ((A.productRoom P.core).real_subset hx)).contains, hx.1.2⟩,
        (P.core.realCentral x ((A.productRoom P.core).real_subset hx)).same_lift⟩
    realRawRoot := fun sign x hx =>
      (P.core.realRawRoot sign x ((A.productRoom P.core).real_subset hx)).map fun r =>
        ⟨r.representative, ⟨r.contains, hx.1.2⟩, r.same_lift⟩
    realFunction := fun x => A.value (fun j => (x (Fin.castAdd k j) : ℂ))
    realFunction_analytic := by
      intro x hx
      exact ((A.analytic _ hx.1.2).restrictScalars (𝕜 := ℝ)).comp
        ((realOrdinaryProjection n k).analyticAt x)
    realFunction_identity := fun _ _ => rfl
    transitionDomains := fun t => A.domain :: coordinateTransitionLists P.core t
    labelDomains := fun x => A.domain :: coordinateLabelLists P.core x
    useDomains := fun u => A.domain :: coordinateUseLists P.core u
    transitionDomains_nhds := by
      intro t U hU
      rcases List.mem_cons.mp hU with rfl | hU
      · exact A.isOpen.mem_nhds A.contains
      · exact (coordinateItemLists_nhds P.core).1 t U hU
    labelDomains_nhds := by
      intro x U hU
      rcases List.mem_cons.mp hU with rfl | hU
      · exact A.isOpen.mem_nhds A.contains
      · exact (coordinateItemLists_nhds P.core).2.1 x U hU
    useDomains_nhds := by
      intro u U hU
      rcases List.mem_cons.mp hU with rfl | hU
      · exact A.isOpen.mem_nhds A.contains
      · exact (coordinateItemLists_nhds P.core).2.2 u U hU
    transitionDomains_open := by
      intro t U hU
      rcases List.mem_cons.mp hU with rfl | hU
      · exact A.isOpen
      · exact (coordinateItemLists_open P.core).1 t U hU
    labelDomains_open := by
      intro x U hU
      rcases List.mem_cons.mp hU with rfl | hU
      · exact A.isOpen
      · exact (coordinateItemLists_open P.core).2.1 x U hU
    useDomains_open := by
      intro u U hU
      rcases List.mem_cons.mp hU with rfl | hU
      · exact A.isOpen
      · exact (coordinateItemLists_open P.core).2.2 u U hU
    transitionDomains_budget := by
      intro t B U hB hU
      rcases List.mem_cons.mp hU with rfl | hU
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (coordinateTransitionLists_budget P.core t B U hB hU) }

theorem Input.core_realDomain (A : Input n b) (P : RealPacketField Tag F n b) :
    (A.core P).realDomain =
      P.core.realDomain ∩ {x | (fun j => (x (Fin.castAdd k j) : ℂ)) ∈ A.domain} := by
  ext x
  change ((fun j => x (Fin.castAdd k j)) ∈ P.core.ordinaryDomain ∧
      (fun j => (x (Fin.castAdd k j) : ℂ)) ∈ A.domain) ∧
      (fun j => x (Fin.natAdd n j)) ∈ P.core.freeDomain ↔ _
  rw [Set.mem_inter_iff, P.core.real_domain_product]
  tauto

theorem Input.core_realFunction (A : Input n b) (P : RealPacketField Tag F n b)
    (x : Space (n + k)) (hx : x ∈ (A.core P).realDomain) :
    (A.core P).realFunction x = (A.realValue (fun j => x (Fin.castAdd k j)) : ℂ) :=
  A.real_eq _ hx.1.2

theorem Input.core_real_imaginary (A : Input n b) (P : RealPacketField Tag F n b)
    (x : Space (n + k)) (hx : x ∈ (A.core P).realDomain) :
    ((A.core P).realFunction x).im = 0 := by
  rw [A.core_realFunction P x hx, Complex.ofReal_im]

end Hilbert16.OrdinaryPacketPackages.FunctionSource
