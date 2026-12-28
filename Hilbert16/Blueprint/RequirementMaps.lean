import Hilbert16.Blueprint.Pending.RequirementFlatten
import Hilbert16.Blueprint.Pending.RequirementMapComp
import Hilbert16.Blueprint.Pending.RequirementMapLeftInverse
import Hilbert16.Blueprint.Pending.RequirementMapMono
/-! # Ordinary domain requirements along ordinary coordinate maps

A request map that changes ordinary coordinates sends the ordinary room of a request to its
preimage under the coordinate map, and it sends the request's ordinary domain requirements to
their preimages under the same map; joins of finitely many requests concatenate their lists.
This module collects the list facts that carry the requirement conjunct of
`PacketRequest.Refines` through such maps.
Source: 03-separation.tex:91–98; 04-calculus.tex:34–77,245–313. -/
