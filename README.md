# The Equidistant Dimension of Three-Factor Hamming Graphs

Proof supplement to [Jin Xu, preprint v2.1](https://doi.org/10.5281/zenodo.25666728).

Each comparator names the exact targets for one mechanical check. Its challenge imports only Mathlib. Only the specifications use placeholders. The proofs use at most propositional extensionality, classical choice and quotient soundness.

* [dimension](comparator-dimension.json) (11 targets). Sections 1, 3 and 8. Graph distance, the projection bound, monotonicity, the upper bound and the exact minimum, with normalization and the restricted growth encoding.
* [binary](comparator-binary.json) (11 targets). Sections 1, 2 and 6. Binary transversals, forbidden pairs, the two enumeration formulas, bounds and growth.
* [cross](comparator-cross.json) (12 targets). Section 8. The weights in the independent enumeration and the total before testing.
* [projection](comparator-projection.json) (31 targets). Sections 3, 4 and 8. Support restriction and extension, placement, and the two rejection criteria.
* [catalogue](comparator-catalogue.json) (28 targets). Sections 4, 5 and 8. The catalogue of 219 representatives, all extension flags, separation, support counts and stabilizer orders.
* [asymptotic](comparator-asymptotic.json) (52 targets). Sections 3 and 7. Partial diagonals, the injective-column criterion, word counts, collision estimates and limiting proportions.
* [exclusions](comparator-exclusions.json) (8 targets). Section 3. Exhaustion certificates, nonexistence in the first three searches, partition sizes and the sum of the recorded rejection counts.
* [examples](comparator-examples.json) (19 targets). Sections 2 through 4. Explicit constructions, matching sets, binary bounds and the incomparable spare flags.
* [partition](comparator-partition.json) (9 targets). Section 3. Restricted growth coding, the adjacent generators of the stabilizer and completeness of orbit reduction.
* [assembly](comparator-assembly.json) (66 targets). Sections 1, 5 and 6. Counts of actual minimum sets, nested boxes, changes of dimension and all growth signs.
* [special](comparator-special.json) (31 targets). Sections 5 and 6. The exceptional family of 36 sets, survival and double counting.
* [bridge](comparator-bridge.json) (27 targets). Sections 4, 5 and 8. Completeness of the catalogue, the orbit fibres and the number of embeddings.
* [classification](comparator-classification.json) (6 targets). Abstract and Theorem 5. The complete rule in both directions, and decline with unchanged dimension.
* [transport](comparator-transport.json) (5 targets). Lemma 3. Arbitrary nonempty row sets with the same equality partitions and spare-letter flags.
* [formula](comparator-formula.json) (34 targets). Sections 5, 6 and 8. The symmetric expansion, fixed supports, inversion and arithmetic of transitions.
* [canonical](comparator-canonical.json) (17 targets). Sections 4 and 5. Canonical words classify isomorphism and their multiplicity gives the stabilizer order.
* [census](comparator-census.json) (6 targets). Section 8. Identification of the two enumerations on prescribed supports, including zero counts.

Run `lake build` with the pinned toolchain. A mechanical preflight does not constitute peer review or permanent registration.
