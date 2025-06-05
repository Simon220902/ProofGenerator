module ParseSequent

open FSharp.Text.Lexing
open System
open System.Text
open ProofSyntax
open FormulaParser

let parseSequent (s : string) : ((Formula list) * Formula) option =
    try
        let lexbuf = LexBuffer<char>.FromString s
        let res : (Formula list) * Formula = FormulaParser.Sequent FormulaLexer.Token lexbuf
        Some res
    with
    | _ -> None