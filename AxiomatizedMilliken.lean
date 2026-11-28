/-
# Public endpoints

Every project module must be reachable from these imports (checked by
scripts/check_source.py). Keep the umbrella focused on the unconditional
partition theorems, the shape monoid, Ellentuck and applications.
-/
import AxiomatizedMilliken.PigeonholeMain
import AxiomatizedMilliken.ShapeMonoid
import AxiomatizedMilliken.Ellentuck.FiniteColouring
import AxiomatizedMilliken.Applications.ProfileCertificate

import AxiomatizedMilliken.Applications.ProfileRepresentation
