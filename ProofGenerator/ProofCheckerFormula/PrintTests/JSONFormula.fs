module JSONFormula

printfn "NOT IMPLEMENTED"

// open ProofSyntax

// open System
// open System.Text.Json
// open System.Text.Json.Serialization

// type FormulaConverter() =
//     inherit JsonConverter<Formula>()

//     override _.Write(writer, formula, options) =
//         let json = 
//             match formula with
//             | Top -> JsonSerializer.Serialize(["Top"], options)
//             | Bot -> JsonSerializer.Serialize(["Bot"], options)
//             | Neg f -> JsonSerializer.Serialize(["Neg"; f], options)
//             | Con (f1, f2) -> JsonSerializer.Serialize(["Con"; f1; f2], options)
//             | Dis (f1, f2) -> JsonSerializer.Serialize(["Dis"; f1; f2], options)
//             | Imp (f1, f2) -> JsonSerializer.Serialize(["Imp"; f1; f2], options)
//             | Pred (p, terms) -> JsonSerializer.Serialize(["Pred"; p; terms], options)
//             | All (v, f) -> JsonSerializer.Serialize(["All"; v; f], options)
//             | Exi (v, f) -> JsonSerializer.Serialize(["Exi"; v; f], options)
//             | Eq (t1, t2) -> JsonSerializer.Serialize(["Eq"; t1; t2], options)
//         writer.WriteRawValue(json)

//     override _.Read(reader, typeToConvert, options) =
//         let json = JsonSerializer.Deserialize<string list>(reader.GetString(), options)
//         match json with
//         | ["Top"] -> Top
//         | ["Bot"] -> Bot
//         | ["Neg"; f] -> Neg (JsonSerializer.Deserialize<Formula>(f, options))
//         | ["Con"; f1; f2] -> Con (JsonSerializer.Deserialize<Formula>(f1, options), JsonSerializer.Deserialize<Formula>(f2, options))
//         | ["Dis"; f1; f2] -> Dis (JsonSerializer.Deserialize<Formula>(f1, options), JsonSerializer.Deserialize<Formula>(f2, options))
//         | ["Imp"; f1; f2] -> Imp (JsonSerializer.Deserialize<Formula>(f1, options), JsonSerializer.Deserialize<Formula>(f2, options))
//         | ["Pred"; p; terms] -> Pred (p, JsonSerializer.Deserialize<Term list>(terms, options))
//         | ["All"; v; f] -> All (v, JsonSerializer.Deserialize<Formula>(f, options))
//         | ["Exi"; v; f] -> Exi (v, JsonSerializer.Deserialize<Formula>(f, options))
//         | ["Eq"; t1; t2] -> Eq (t1, t2)
//         | _ -> failwith "Invalid JSON format for Formula"


// let options = JsonSerializerOptions()
// options.Converters.Add(FormulaConverter()) // Register custom converter

// let runSerializerAndDeserializer () =
//     let formulaList: (Formula * Formula) list = 
//         [ (Top, Bot); (Neg Top, Con (Top, Bot)) ]

//     let json = JsonSerializer.Serialize(formulaList, options)
//     printfn "Serialized JSON:\n%s" json